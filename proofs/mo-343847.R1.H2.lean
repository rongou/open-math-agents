import OMAReductions.R_mo_343847_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-343847.lean (author @mjkang-estrella)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_mo_343847), followed by this step's proof.

/-! Sun's two Franel congruences modulo the cube of an odd prime.
The proof follows Guo-Shuai Mao's two congruence arguments, with finite proofs of the
combinatorial transforms and the harmonic evaluations. -/

open Finset

namespace OMA.FranelCongruences

private abbrev integralRat (p : ℕ) [Fact p.Prime] : Subring ℚ :=
  (Rat.padicValuation p).integer

private def Cong (p : ℕ) [Fact p.Prime] (n : ℕ) (a b : ℚ) : Prop :=
  (a - b) / (p : ℚ) ^ n ∈ integralRat p

variable {p n m : ℕ} [Fact p.Prime]

private lemma prime_cast_ne_zero : (p : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero

private lemma integralRat_iff (a : ℚ) :
    a ∈ integralRat p ↔ 0 ≤ padicValRat p a := by
  change Rat.padicValuation p a ≤ 1 ↔ _
  by_cases ha : a = 0
  · simp [ha]
  · simp [Rat.padicValuation, ha, ← WithZero.exp_zero, -WithZero.exp_neg]

private lemma congr_iff (a b : ℚ) :
    Cong p n a b ↔ 0 ≤ padicValRat p ((a - b) / (p : ℚ) ^ n) :=
  integralRat_iff _

private lemma integralRat_int (a : ℤ) : (a : ℚ) ∈ integralRat p :=
  Int.padicValuation_le_one p a

private lemma integralRat_nat (a : ℕ) : (a : ℚ) ∈ integralRat p :=
  (integralRat_iff _).mpr (zero_le_padicValRat_of_nat a)

private lemma integralRat_inv_of_val_one {a : ℚ} (ha : Rat.padicValuation p a = 1) :
    a⁻¹ ∈ integralRat p :=
  show Rat.padicValuation p a⁻¹ ≤ 1 by rw [map_inv₀, ha, inv_one]

private lemma val_eq_one_of_nat {a : ℕ} (ha : ¬p ∣ a) :
    Rat.padicValuation p (a : ℚ) = 1 := by
  rw [← Int.cast_natCast, Rat.padicValuation_cast, Int.padicValuation_eq_one_iff,
    Int.natCast_dvd_natCast]
  exact ha

private lemma integralRat_inv_of_lt {a : ℕ} (ha : 0 < a) (hlt : a < p) :
    ((a : ℚ)⁻¹) ∈ integralRat p :=
  integralRat_inv_of_val_one (val_eq_one_of_nat (fun h ↦ (Nat.not_dvd_of_pos_of_lt ha hlt) h))

private lemma Cong.refl (a : ℚ) : Cong p n a a := by
  simp [Cong]

private lemma Cong.symm {a b : ℚ} (h : Cong p n a b) : Cong p n b a := by
  rw [Cong, ← neg_sub a b, neg_div]
  exact (integralRat p).neg_mem h

private lemma Cong.trans {a b c : ℚ} (h₁ : Cong p n a b) (h₂ : Cong p n b c) :
    Cong p n a c := by
  rw [Cong, ← sub_add_sub_cancel a b c, add_div]
  exact (integralRat p).add_mem h₁ h₂

private lemma Cong.add {a b c d : ℚ} (h₁ : Cong p n a b) (h₂ : Cong p n c d) :
    Cong p n (a + c) (b + d) := by
  rw [Cong, show a + c - (b + d) = (a-b) + (c-d) by ring, add_div]
  exact (integralRat p).add_mem h₁ h₂

private lemma Cong.neg {a b : ℚ} (h : Cong p n a b) : Cong p n (-a) (-b) := by
  rw [Cong, show -a - -b = -(a - b) by ring, neg_div]
  exact (integralRat p).neg_mem h

private lemma Cong.sub {a b c d : ℚ} (h₁ : Cong p n a b) (h₂ : Cong p n c d) :
    Cong p n (a - c) (b - d) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

private lemma Cong.mul_left {a b t : ℚ} (h : Cong p n a b)
    (ht : t ∈ integralRat p) : Cong p n (t * a) (t * b) := by
  rw [Cong, ← mul_sub, mul_div_assoc]
  exact (integralRat p).mul_mem ht h

private lemma Cong.mul_right {a b t : ℚ} (h : Cong p n a b)
    (ht : t ∈ integralRat p) : Cong p n (a * t) (b * t) := by
  simpa only [mul_comm] using h.mul_left ht

private lemma Cong.mul {a b c d : ℚ} (h₁ : Cong p n a b) (h₂ : Cong p n c d)
    (hb : b ∈ integralRat p) (hc : c ∈ integralRat p) : Cong p n (a * c) (b * d) :=
  (h₁.mul_right hc).trans (h₂.mul_left hb)

private lemma Cong.integral_left {a b : ℚ} (h : Cong p n a b)
    (hb : b ∈ integralRat p) : a ∈ integralRat p := by
  have hpn := pow_ne_zero n (prime_cast_ne_zero (p := p))
  have hi := (integralRat p).mul_mem h ((integralRat p).pow_mem (integralRat_nat p) n)
  change (a - b) / (p : ℚ) ^ n * (p : ℚ) ^ n ∈ integralRat p at hi
  rw [div_mul_cancel₀ _ hpn] at hi
  simpa only [sub_add_cancel] using (integralRat p).add_mem hi hb

private lemma Cong.descend {a b : ℚ} (h : Cong p n a b) (hm : m ≤ n) : Cong p m a b := by
  have hpn := prime_cast_ne_zero (p := p)
  have hi := (integralRat p).mul_mem h ((integralRat p).pow_mem (integralRat_nat p) (n - m))
  change (a-b) / (p : ℚ)^n * (p : ℚ)^(n-m) ∈ integralRat p at hi
  have heq : (a-b) / (p : ℚ)^n * (p : ℚ)^(n-m) = (a-b) / (p : ℚ)^m := by
    have hpw : (p : ℚ)^n = (p : ℚ)^(n-m) * (p : ℚ)^m := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    rw [hpw]
    field_simp [pow_ne_zero _ hpn]
  rw [heq] at hi
  exact hi

private lemma Cong.mul_prime_pow_iff (a b : ℚ) :
    Cong p (m+n) ((p : ℚ)^m*a) ((p : ℚ)^m*b) ↔ Cong p n a b := by
  have hp0 := prime_cast_ne_zero (p := p)
  rw [Cong, Cong, ← mul_sub, pow_add]
  field_simp [pow_ne_zero _ hp0]

private lemma Cong.of_mul_prime_pow {a b : ℚ} {h : ℕ}
    (hab : Cong p (h + n) ((p : ℚ)^h*a) ((p : ℚ)^h*b)) : Cong p n a b :=
  (Cong.mul_prime_pow_iff a b).mp hab

private lemma Cong.mul_prime_pow {a b : ℚ} (hab : Cong p n a b) (h : ℕ) :
    Cong p (h+n) ((p : ℚ)^h*a) ((p : ℚ)^h*b) :=
  (Cong.mul_prime_pow_iff a b).mpr hab

private lemma Cong.mul_div {a b t : ℚ} (h : Cong p n a b)
    (ht : t⁻¹ ∈ integralRat p) : Cong p n (a / t) (b / t) := by
  simpa only [div_eq_mul_inv] using h.mul_right ht

private lemma Cong.inv {a b : ℚ} (h : Cong p n a b) (ha : a ≠ 0) (hb : b ≠ 0)
    (hai : a⁻¹ ∈ integralRat p) (hbi : b⁻¹ ∈ integralRat p) : Cong p n a⁻¹ b⁻¹ := by
  have hc := h.symm.mul_left ((integralRat p).mul_mem hai hbi)
  convert hc using 1 <;> field_simp

private lemma Cong.div {a b c d : ℚ} (h₁ : Cong p n a b) (h₂ : Cong p n c d)
    (hb : b ∈ integralRat p) (hc : c ≠ 0) (hd : d ≠ 0)
    (hci : c⁻¹ ∈ integralRat p) (hdi : d⁻¹ ∈ integralRat p) :
    Cong p n (a / c) (b / d) := by
  simpa only [div_eq_mul_inv] using h₁.mul (h₂.inv hc hd hci hdi) hb hci

private lemma Cong.sum {ι : Type*} {s : Finset ι} {a b : ι → ℚ}
    (hab : ∀ i ∈ s, Cong p n (a i) (b i)) : Cong p n (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  rw [Cong, ← sum_sub_distrib, sum_div]
  exact (integralRat p).sum_mem hab

private lemma Cong.prod {ι : Type*} {s : Finset ι} {a b : ι → ℚ}
    (hb : ∀ i ∈ s, b i ∈ integralRat p) (hab : ∀ i ∈ s, Cong p n (a i) (b i)) :
    Cong p n (∏ i ∈ s, a i) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Cong.refl]
  | insert i s his ih =>
    simp only [Finset.prod_insert his]
    have hbi := hb i (Finset.mem_insert_self _ _)
    have hbs : ∀ j ∈ s, b j ∈ integralRat p :=
      fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)
    have hc := ih hbs (fun j hj ↦ hab j (Finset.mem_insert_of_mem hj))
    have hd := hab i (Finset.mem_insert_self _ _)
    simpa only [mul_comm (∏ j ∈ s, a j), mul_comm (∏ j ∈ s, b j)] using
      hc.mul hd ((integralRat p).prod_mem hbs) (hd.integral_left hbi)

private lemma Cong.pow {a b : ℚ} (h : Cong p n a b) (hb : b ∈ integralRat p) (k : ℕ) :
    Cong p n (a ^ k) (b ^ k) := by
  simpa only [Finset.prod_const, Finset.card_range] using
    Cong.prod (s := Finset.range k) (a := fun _ ↦ a) (b := fun _ ↦ b) (fun _ _ ↦ hb) (fun _ _ ↦ h)

private lemma Cong.of_integral {a : ℚ} (h : a ∈ integralRat p) : Cong p 0 a 0 := by
  simpa [Cong] using h

private lemma Cong.of_error {a b t : ℚ} (h : a - b = (p : ℚ) ^ n * t)
    (ht : t ∈ integralRat p) : Cong p n a b := by
  rw [Cong, h, mul_div_cancel_left₀ _ (pow_ne_zero _ (prime_cast_ne_zero (p := p)))]
  exact ht

private lemma Cong.of_int_dvd {a b : ℤ} (h : (p : ℤ)^n ∣ a-b) :
    Cong p n (a : ℚ) (b : ℚ) := by
  obtain ⟨c, hc⟩ := h
  have hu : (a : ℚ) - (b : ℚ) = (p : ℚ)^n * (c : ℚ) := by exact_mod_cast hc
  rw [Cong, hu, mul_div_cancel_left₀ _ (pow_ne_zero _ (prime_cast_ne_zero (p := p)))]
  exact integralRat_int _

private lemma Cong.of_zmod {a b : ℤ} (h : (a : ZMod p) = (b : ZMod p)) :
    Cong p 1 (a : ℚ) (b : ℚ) := by
  apply Cong.of_int_dvd
  rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  exact h

private lemma Cong.of_zmod_nat {a b : ℕ} (h : (a : ZMod p) = (b : ZMod p)) :
    Cong p 1 (a : ℚ) (b : ℚ) := by
  simpa only [Int.cast_natCast] using
    (Cong.of_zmod (a := (a : ℤ)) (b := (b : ℤ)) (by simpa only [Int.cast_natCast] using h))

end OMA.FranelCongruences

namespace OMA.FranelCongruences

open OMA.S_mo_343847

private def harmonic (s n : ℕ) : ℚ :=
  ∑ k ∈ range n, 1 / ((k + 1 : ℕ) : ℚ) ^ s

private def rise (a : ℚ) (n : ℕ) : ℚ :=
  ∏ i ∈ range n, (a + (i : ℚ))

private def central (k : ℕ) : ℕ := (2 * k).choose k

private def firstSum (p : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 (p - 1), (franel (k - 1) : ℚ) / (k * 8 ^ (k - 1))

private def secondSum (p : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 (p - 1), (franel k : ℚ) / (k * 8 ^ k)

private def secondWeight (p : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 (p - 1), (franel k : ℚ) / (k * 8 ^ k) * harmonic 2 (k - 1)

private def domb (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), (n.choose k) ^ 2 * central k * central (n - k)

private def franelKernel (n j : ℕ) : ℚ :=
  if 2 * j ≤ n then
    (central j : ℚ) / 16 ^ j * rise (1 / 2) (n - j) ^ 2 /
      (((n - 2 * j).factorial : ℚ) * n.factorial)
  else 0

private def endpoint (m j : ℕ) : ℚ :=
  4 * ((central j : ℚ) / 16 ^ j) * rise (1 / 2) (2 * m - j) ^ 2 /
    ((2 * (j : ℚ) + 1) ^ 2 * ((2 * m - 1 - 2 * j).factorial : ℚ) * (2 * m).factorial)

private lemma bernoulli_integral {p j : ℕ} [Fact p.Prime] (h : j + 1 < p) :
    bernoulli j ∈ integralRat p := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j = 0
    · simp [hj]
    have he := sum_bernoulli (j + 1)
    rw [sum_range_succ, Nat.choose_succ_self_right, if_neg (by omega)] at he
    push_cast at he
    have hden : (j : ℚ) + 1 ≠ 0 := by positivity
    have heq : bernoulli j =
        -(∑ i ∈ range j, ((j + 1).choose i : ℚ) * bernoulli i) / ((j : ℚ) + 1) := by
      apply (eq_div_iff hden).mpr
      linarith only [he]
    rw [heq, div_eq_mul_inv]
    apply (integralRat p).mul_mem
    · refine (integralRat p).neg_mem ((integralRat p).sum_mem fun i hi ↦ ?_)
      have hi' := mem_range.mp hi
      exact (integralRat p).mul_mem (integralRat_nat _) (ih i hi' (by omega))
    · simpa only [Nat.cast_add, Nat.cast_one] using
        (integralRat_inv_of_lt (p := p) (a := j + 1) (by omega) h)

private lemma faulhaber_first_order {p e : ℕ} [Fact p.Prime] (he : 0 < e) (hp : e + 1 < p) :
    Cong p 2 (∑ k ∈ range p, (k : ℚ) ^ e) ((p : ℚ) * bernoulli e) := by
  rw [sum_range_pow, sum_range_succ, Nat.choose_succ_self_right,
    show e + 1 - e = 1 by omega, pow_one, Nat.cast_add, Nat.cast_one]
  have he0 : (e : ℚ) + 1 ≠ 0 := by positivity
  rw [show bernoulli e * ((e : ℚ) + 1) * p / ((e : ℚ) + 1) =
    (p : ℚ) * bernoulli e by field_simp]
  have hden : ((e : ℚ) + 1)⁻¹ ∈ integralRat p := by
    simpa only [Nat.cast_add, Nat.cast_one] using integralRat_inv_of_lt (by omega : 0 < e + 1) hp
  have hz : Cong p 2
      (∑ i ∈ range e, bernoulli i * ((e + 1).choose i : ℚ) *
        (p : ℚ) ^ (e + 1 - i) / ((e : ℚ) + 1))
      (∑ _i ∈ range e, (0 : ℚ)) := by
    refine Cong.sum fun i hi ↦ ?_
    have hil := mem_range.mp hi
    have hI : bernoulli i * ((e + 1).choose i : ℚ) *
        (p : ℚ) ^ (e - 1 - i) / ((e : ℚ) + 1) ∈ integralRat p := by
      rw [div_eq_mul_inv]
      exact (integralRat p).mul_mem ((integralRat p).mul_mem
        ((integralRat p).mul_mem (bernoulli_integral (by omega)) (integralRat_nat _))
        ((integralRat p).pow_mem (integralRat_nat p) _)) hden
    have hZ := (Cong.of_integral hI).mul_prime_pow 2
    rw [show e + 1 - i = 2 + (e - 1 - i) by omega, pow_add]
    convert hZ using 1 <;> (try simp) <;> ring
  rw [sum_const_zero] at hz
  simpa using hz.add (Cong.refl ((p : ℚ) * bernoulli e))

private lemma Cong.prime_zero {p : ℕ} [Fact p.Prime] : Cong p 1 (p : ℚ) 0 := by
  simpa using ((Cong.of_integral ((integralRat p).one_mem)).mul_prime_pow 1)

private lemma fermat_rat {p a : ℕ} [Fact p.Prime] (ha : 0 < a) (hap : a < p) :
    Cong p 1 ((a : ℚ) ^ (p - 1)) 1 := by
  have hz : (a : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt ha hap
  simpa only [Nat.cast_pow, Nat.cast_one] using
    (Cong.of_zmod_nat (a := a ^ (p - 1)) (b := 1)
      (by simpa only [Nat.cast_pow, Nat.cast_one] using ZMod.pow_card_sub_one_eq_one hz))

private lemma pow_sub_prime {p : ℕ} [Fact p.Prime] {x : ℚ}
    (hx : x ∈ integralRat p) (e : ℕ) :
    Cong p 2 ((x - p) ^ (e + 1)) (x ^ (e + 1) - (p : ℚ) * ((e : ℚ) + 1) * x ^ e) := by
  induction e with
  | zero => simpa using (Cong.refl (p := p) (n := 2) (x - p))
  | succ e ih =>
    let R := integralRat p
    have hpR : (p : ℚ) ∈ R := integralRat_nat p
    have heR : (e : ℚ) + 1 ∈ R := R.add_mem (integralRat_nat e) R.one_mem
    have hpoly : x ^ (e + 1) - (p : ℚ) * ((e : ℚ) + 1) * x ^ e ∈ R :=
      R.sub_mem (R.pow_mem hx _) (R.mul_mem (R.mul_mem hpR heR) (R.pow_mem hx _))
    have h := ih.mul (Cong.refl (x - p)) hpoly (R.sub_mem hx hpR)
    rw [pow_succ] at ⊢
    refine h.trans ?_
    let main := x ^ (e + 1 + 1) - (p : ℚ) * (((e + 1 : ℕ) : ℚ) + 1) * x ^ (e + 1)
    have hz := (Cong.of_integral (p := p) (R.mul_mem heR (R.pow_mem hx e))).mul_prime_pow 2
    have hh := (Cong.refl (p := p) (n := 2) main).add hz
    convert hh using 1
    · dsimp only [main]
      push_cast
      rw [pow_succ x (e+1), pow_succ x e]
      ring
    · simp [main]

private lemma sum_residue_pairs (f : ℕ → ℚ) (m : ℕ) :
    (∑ k ∈ range (2 * m), f (k + 1)) =
      ∑ k ∈ range m, (f (2 * (k + 1)) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    conv_lhs => rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      sum_range_succ, sum_range_succ]
    rw [sum_range_succ, ← ih, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
    ring

private lemma double_pow_sum {p m : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1) (e : ℕ) :
    Cong p 2 (∑ k ∈ range (2 * m), (((k + 1 : ℕ) : ℚ) ^ (e + 1)))
      ((2 : ℚ) ^ (e + 1) * (∑ k ∈ range (2 * m), (((k + 1 : ℕ) : ℚ) ^ (e + 1))) -
        (p : ℚ) * ((e : ℚ) + 1) * 2 ^ e *
          (∑ k ∈ range m, (((m + k + 1 : ℕ) : ℚ) ^ e))) := by
  have hpq : (p : ℚ) = 2 * (m : ℚ) + 1 := by exact_mod_cast hp
  have hodd (k : ℕ) : ((2 * k + 1 : ℕ) : ℚ) = 2 * ((m + k + 1 : ℕ) : ℚ) - p := by
    rw [hpq]
    push_cast
    ring
  have h (k : ℕ) :
      Cong p 2
        ((((2 * (k + 1) : ℕ) : ℚ) ^ (e + 1)) + (((2 * k + 1 : ℕ) : ℚ) ^ (e + 1)))
        ((((2 * (k + 1) : ℕ) : ℚ) ^ (e + 1)) +
          ((2 : ℚ) * ((m + k + 1 : ℕ) : ℚ)) ^ (e + 1) -
          (p : ℚ) * ((e : ℚ) + 1) * ((2 : ℚ) * ((m + k + 1 : ℕ) : ℚ)) ^ e) := by
    rw [hodd, add_sub_assoc]
    exact (Cong.refl _).add (pow_sub_prime ((integralRat p).mul_mem
      (by norm_num : (2 : ℚ) ∈ integralRat p) (integralRat_nat _)) e)
  have hs := Cong.sum (s := range m) (fun k _ ↦ h k)
  have hsplit : (∑ k ∈ range (2 * m), (((k + 1 : ℕ) : ℚ) ^ (e + 1))) =
      (∑ k ∈ range m, (((k + 1 : ℕ) : ℚ) ^ (e + 1))) +
      (∑ k ∈ range m, (((m + k + 1 : ℕ) : ℚ) ^ (e + 1))) := by
    rw [show 2 * m = m + m by omega, sum_range_add]
  convert hs using 1
  · exact sum_residue_pairs (fun k ↦ (k : ℚ) ^ (e + 1)) m
  · simp only [hsplit, sum_sub_distrib, sum_add_distrib, Nat.cast_mul, Nat.cast_ofNat, mul_pow,
      ← mul_sum, mul_assoc]
    ring

private lemma fermat_inverse_cube {p a : ℕ} [Fact p.Prime] (h5 : 5 ≤ p)
    (ha : 0 < a) (hap : a < p) :
    Cong p 1 ((a : ℚ) ^ (p - 4)) (1 / (a : ℚ) ^ 3) := by
  have h := fermat_rat ha hap
  rw [show p - 1 = (p - 4) + 3 by omega, pow_add] at h
  have hunit : ((a : ℚ) ^ 3)⁻¹ ∈ integralRat p := by
    rw [← inv_pow]
    exact (integralRat p).pow_mem (integralRat_inv_of_lt ha hap) _
  have h' := h.mul_div hunit
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 3 (Nat.cast_ne_zero.mpr ha.ne'))] at h'
  exact h'

private lemma reflect_inverse_cube {p a : ℕ} [Fact p.Prime] (ha : 0 < a) (hap : a < p) :
    Cong p 1 (1 / ((p - a : ℕ) : ℚ) ^ 3) (-(1 / (a : ℚ) ^ 3)) := by
  have he : Cong p 1 ((p - a : ℕ) : ℚ) (-(a : ℚ)) := by
    rw [Nat.cast_sub (by omega : a ≤ p), ← zero_sub (a : ℚ)]
    exact Cong.prime_zero.sub (Cong.refl _)
  have hainv := integralRat_inv_of_lt (p := p) ha hap
  have hbinv := integralRat_inv_of_lt (p := p) (a := p - a) (by omega) (by omega)
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb0 : ((p - a : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show p - a ≠ 0 by omega)
  have hi := he.inv hb0 (neg_ne_zero.mpr ha0) hbinv
    (by simpa only [inv_neg] using (integralRat p).neg_mem hainv)
  have h := hi.pow (by simpa only [inv_neg] using (integralRat p).neg_mem hainv) 3
  simpa only [one_div, ← inv_pow, inv_neg, neg_pow, show (-1 : ℚ) ^ 3 = -1 by norm_num,
    neg_one_mul] using h

private lemma sum_upper_inverse_cubes {p m : ℕ} [Fact p.Prime]
    (hp : p = 2 * m + 1) (h5 : 5 ≤ p) :
    Cong p 1 (∑ k ∈ range m, ((m + k + 1 : ℕ) : ℚ) ^ (p - 4)) (-harmonic 3 m) := by
  rw [← sum_range_reflect (fun k ↦ (((m + k + 1 : ℕ) : ℚ) ^ (p - 4))) m,
    harmonic, ← sum_neg_distrib]
  refine Cong.sum fun k hk ↦ ?_
  have hk' := mem_range.mp hk
  have hka : 0 < p - (k + 1) := by omega
  have hkp : p - (k + 1) < p := by omega
  rw [show m + (m - 1 - k) + 1 = p - (k + 1) by omega]
  exact (fermat_inverse_cube h5 hka hkp).trans (reflect_inverse_cube (by omega) (by omega))

private lemma reciprocal_cubes_half {p m : ℕ} [Fact p.Prime]
    (hp : p = 2 * m + 1) (h5 : 5 ≤ p) :
    Cong p 1 (harmonic 3 m) (-2 * bernoulli (p - 3)) := by
  let R := integralRat p
  let e := p - 4
  have he : e + 1 = p - 3 := by dsimp [e]; omega
  let S := ∑ k ∈ range (2 * m), (((k + 1 : ℕ) : ℚ) ^ (e + 1))
  let U := ∑ k ∈ range m, (((m + k + 1 : ℕ) : ℚ) ^ e)
  let B := bernoulli (p - 3)
  let d : ℚ := 2 ^ (e + 1)
  let t : ℚ := 2 ^ e
  have hsums : (∑ k ∈ range p, (k : ℚ) ^ (e + 1)) = S := by
    dsimp only [S]
    rw [hp, sum_range_succ']
    simp
  have hF : Cong p 2 S ((p : ℚ) * B) := by
    have h := faulhaber_first_order (p := p) (e := e + 1) (by omega) (by omega)
    rw [hsums, he] at h
    exact h
  have hD : Cong p 2 S (d * S - (p : ℚ) * ((e : ℚ) + 1) * t * U) :=
    double_pow_sum hp e
  have htwo : (2 : ℚ) ∈ R := integralRat_nat 2
  have hD' := hF.symm.trans (hD.trans ((hF.mul_left (R.pow_mem htwo _)).sub (Cong.refl _)))
  have hc : Cong p 1 B (d * B - ((e : ℚ) + 1) * t * U) := by
    apply Cong.of_mul_prime_pow (h := 1)
    convert hD' using 1 <;> simp only [pow_one] <;> ring
  have hf := fermat_rat (p := p) (a := 2) (by omega) (by omega)
  have h4 : Cong p 1 (4 * d) 1 := by
    rw [show p - 1 = 2 + (e + 1) by dsimp [e]; omega, pow_add] at hf
    exact hf
  have h8 : Cong p 1 (8 * t) 1 := by
    rw [show p - 1 = 3 + e by dsimp [e]; omega, pow_add] at hf
    exact hf
  have hE : Cong p 1 ((e : ℚ) + 1) (-3) := by
    have heq : (e : ℚ) + 1 + 3 = p := by
      exact_mod_cast (show e + 1 + 3 = p by omega)
    rw [show (e : ℚ) + 1 = (p : ℚ) - 3 by linarith only [heq], ← zero_sub (3 : ℚ)]
    exact Cong.prime_zero.sub (Cong.refl _)
  have hB : B ∈ R := bernoulli_integral (by omega)
  have hL : Cong p 1 (8 * d * B) (2 * B) := by
    convert ((h4.mul_right hB).mul_left htwo) using 1 <;> ring
  have hminus3 : (-3 : ℚ) ∈ R := R.neg_mem (integralRat_nat 3)
  have h8t : (8 : ℚ) * t ∈ R := R.mul_mem (integralRat_nat 8) (R.pow_mem htwo _)
  have hU : U ∈ R := R.sum_mem fun _ _ ↦ R.pow_mem (integralRat_nat _) _
  have hU' : Cong p 1 U (-harmonic 3 m) := sum_upper_inverse_cubes hp h5
  have hR : Cong p 1 (8 * ((e : ℚ) + 1) * t * U) (3 * harmonic 3 m) := by
    have h := (hE.mul h8 hminus3 h8t).mul hU' (R.mul_mem hminus3 R.one_mem) hU
    convert h using 1 <;> ring
  have h8c : Cong p 1 (8 * B) (8 * d * B - 8 * ((e : ℚ) + 1) * t * U) := by
    convert (hc.mul_left (integralRat_nat 8)) using 1 <;> ring
  have hr := h8c.trans (hL.sub hR)
  have h₃ : Cong p 1 (3 * harmonic 3 m) (-6 * B) := by
    convert (hr.add (Cong.refl (3 * harmonic 3 m - 8 * B))) using 1 <;> ring
  have hunit : (3 : ℚ)⁻¹ ∈ R :=
    integralRat_inv_of_lt (p := p) (a := 3) (by omega) (by omega)
  convert (h₃.mul_div hunit) using 1 <;> ring

private def upperHarmonic (s m : ℕ) : ℚ :=
  ∑ k ∈ range m, 1 / ((m + k + 1 : ℕ) : ℚ) ^ s

private lemma harmonic_split {p m : ℕ} (hp : p = 2 * m + 1) (s : ℕ) :
    harmonic s (p - 1) = harmonic s m + upperHarmonic s m := by
  unfold harmonic upperHarmonic
  rw [show p - 1 = m + m by omega, sum_range_add]

private lemma upper_harmonic_reflect {p m : ℕ} (hp : p = 2 * m + 1) (s : ℕ) :
    upperHarmonic s m = ∑ k ∈ range m, 1 / ((p - (k + 1) : ℕ) : ℚ) ^ s := by
  unfold upperHarmonic
  rw [← sum_range_reflect (fun k ↦ (1 : ℚ) / ((m + k + 1 : ℕ) : ℚ) ^ s) m]
  exact sum_congr rfl fun k hk ↦ by rw [show m + (m - 1 - k) + 1 = p - (k + 1) by
    have := mem_range.mp hk
    omega]

private lemma upper_cubes {p m : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1) :
    Cong p 1 (upperHarmonic 3 m) (-harmonic 3 m) := by
  rw [upper_harmonic_reflect hp 3, harmonic, ← sum_neg_distrib]
  refine Cong.sum fun k hk ↦ ?_
  have := mem_range.mp hk
  exact reflect_inverse_cube (by omega) (by omega)

private lemma inverse_square_sub {p : ℕ} [Fact p.Prime] {x : ℚ}
    (hx : x ∈ integralRat p) (hx0 : x ≠ 0) (hu0 : x - p ≠ 0)
    (hxi : x⁻¹ ∈ integralRat p) (hui : (x - p)⁻¹ ∈ integralRat p) :
    Cong p 2 (1 / (x - p) ^ 2) (1 / x ^ 2 + 2 * (p : ℚ) / x ^ 3) := by
  let R := integralRat p
  apply Cong.of_error (t := (3 * x - 2 * (p : ℚ)) * (x⁻¹) ^ 3 * ((x - p)⁻¹) ^ 2)
  · field_simp [hx0, hu0]
    <;> ring
  · exact R.mul_mem
      (R.mul_mem (R.sub_mem (R.mul_mem (integralRat_nat 3) hx)
        (R.mul_mem (integralRat_nat 2) (integralRat_nat p))) (R.pow_mem hxi 3))
      (R.pow_mem hui 2)

private lemma reciprocal_squares_double {p m : ℕ} [Fact p.Prime]
    (hp : p = 2 * m + 1) (h5 : 5 ≤ p) :
    Cong p 2 (harmonic 2 (p - 1)) (1 / 4 * harmonic 2 (p - 1) + (p : ℚ) / 4 * upperHarmonic 3 m) := by
  let R := integralRat p
  have h2i : (2 : ℚ)⁻¹ ∈ R := integralRat_inv_of_lt (a := 2) (by omega) (by omega)
  have h (k : ℕ) (hk : k ∈ range m) :
      Cong p 2 (1 / (((2 * (k + 1) : ℕ) : ℚ) ^ 2) + 1 / (((2 * k + 1 : ℕ) : ℚ) ^ 2))
        ((1 / 4 * (1 / ((k + 1 : ℕ) : ℚ)^2) + 1 / 4 * (1 / ((m + k + 1 : ℕ) : ℚ)^2)) +
          ((p : ℚ) / 4 * (1 / ((m + k + 1 : ℕ) : ℚ)^3))) := by
    have hk' := mem_range.mp hk
    let a : ℚ := ((m + k + 1 : ℕ) : ℚ)
    let x : ℚ := 2 * a
    have ha0 : a ≠ 0 := by dsimp [a]; positivity
    have hx0 : x ≠ 0 := by dsimp [x]; positivity
    have hxI : x ∈ R := R.mul_mem (integralRat_nat 2) (integralRat_nat _)
    have hai : a⁻¹ ∈ R := integralRat_inv_of_lt (by omega) (by omega : m + k + 1 < p)
    have hxi : x⁻¹ ∈ R := by
      rw [show x⁻¹ = (2 : ℚ)⁻¹ * a⁻¹ by dsimp only [x]; field_simp]
      exact R.mul_mem h2i hai
    have hxy : x - (p : ℚ) = ((2 * k + 1 : ℕ) : ℚ) := by
      dsimp only [x, a]
      have hh : (p : ℚ) = 2 * (m : ℚ) + 1 := by exact_mod_cast hp
      rw [hh]
      push_cast
      ring
    have hy0 : x - (p : ℚ) ≠ 0 := by rw [hxy]; positivity
    have hyi : (x - (p : ℚ))⁻¹ ∈ R := by
      rw [hxy]
      exact integralRat_inv_of_lt (by omega) (by omega : 2 * k + 1 < p)
    have he := inverse_square_sub hxI hx0 hy0 hxi hyi
    rw [hxy] at he
    have hs := (Cong.refl (1 / (((2 * (k + 1) : ℕ) : ℚ) ^ 2))).add he
    convert hs using 1
    dsimp only [x, a]
    push_cast
    have hK : (k : ℚ) + 1 ≠ 0 := by positivity
    have hM : (m : ℚ) + k + 1 ≠ 0 := by positivity
    field_simp [hK, hM]
    <;> ring
  have hs := Cong.sum h
  convert hs using 1
  · rw [harmonic, show p - 1 = 2 * m by omega]
    exact sum_residue_pairs (fun k ↦ 1 / (k : ℚ) ^ 2) m
  · rw [harmonic_split hp 2]
    simp only [harmonic, upperHarmonic, sum_add_distrib, ← mul_sum]
    ring

private lemma reciprocal_cubes_full {p m : ℕ} [Fact p.Prime]
    (hp : p = 2 * m + 1) (h5 : 5 ≤ p) :
    Cong p 1 (harmonic 3 (p - 1)) 0 := by
  rw [harmonic_split hp 3]
  simpa only [add_neg_cancel] using (Cong.refl (harmonic 3 m)).add (upper_cubes hp)

private lemma reciprocal_squares_full {p m : ℕ} [Fact p.Prime]
    (hp : p = 2 * m + 1) (h5 : 5 ≤ p) :
    Cong p 2 (harmonic 2 (p - 1)) (2 / 3 * (p : ℚ) * bernoulli (p - 3)) := by
  let R := integralRat p
  let H := harmonic 2 (p - 1)
  let U := upperHarmonic 3 m
  let B := bernoulli (p - 3)
  have hu : Cong p 1 U (2 * B) := (upper_cubes hp).trans
    (by simpa only [B, neg_mul, neg_neg] using (reciprocal_cubes_half hp h5).neg)
  have h2i : (2 : ℚ)⁻¹ ∈ R := integralRat_inv_of_lt (a := 2) (by omega) (by omega)
  have h4i : (1 / 4 : ℚ) ∈ R := by
    convert R.pow_mem h2i 2 using 1 <;> norm_num
  have hP : Cong p 2 ((p : ℚ) / 4 * U) ((p : ℚ) * B / 2) := by
    convert (hu.mul_left h4i).mul_prime_pow 1 using 1 <;> rw [pow_one] <;> ring
  have hsum := (reciprocal_squares_double hp h5).trans ((Cong.refl (1 / 4 * H)).add hP)
  have hthree : Cong p 2 (3 * H) (2 * (p : ℚ) * B) := by
    convert (hsum.sub (Cong.refl (1 / 4 * H))).mul_left (integralRat_nat 4) using 1 <;> ring
  have h3i : (3 : ℚ)⁻¹ ∈ R :=
    integralRat_inv_of_lt (a := 3) (by omega) (by omega)
  convert hthree.mul_div h3i using 1 <;> dsimp [H, B] <;> ring

private lemma harmonic_reflect_all (s p : ℕ) :
    harmonic s (p - 1) = ∑ k ∈ range (p - 1), 1 / ((p - (k + 1) : ℕ) : ℚ) ^ s := by
  unfold harmonic
  rw [← sum_range_reflect (fun k ↦ (1 : ℚ) / (((k + 1 : ℕ) : ℚ) ^ s)) (p - 1)]
  exact sum_congr rfl fun k hk ↦ by rw [show (p - 1 - 1 - k) + 1 = p - (k + 1) by
    have := mem_range.mp hk
    omega]

private lemma inverse_reflect_third_order {p a : ℕ} [Fact p.Prime]
    (ha : 0 < a) (hp : a < p) :
    Cong p 3 (1 / ((p - a : ℕ) : ℚ))
      (-(1 / (a : ℚ)) - (p : ℚ) / (a : ℚ) ^ 2 - (p : ℚ) ^ 2 / (a : ℚ) ^ 3) := by
  let R := integralRat p
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb0 : ((p - a : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show p - a ≠ 0 by omega)
  have hpq : ((p - a : ℕ) : ℚ) = (p : ℚ) - a := Nat.cast_sub (le_of_lt hp)
  apply Cong.of_error (t := ((a : ℚ)⁻¹) ^ 3 * (((p - a : ℕ) : ℚ)⁻¹))
  · rw [hpq] at hb0 ⊢
    field_simp [ha0, hb0]
    <;> ring
  · exact R.mul_mem (R.pow_mem (integralRat_inv_of_lt ha hp) 3)
      (integralRat_inv_of_lt (by omega) (by omega))

private lemma inverse_square_reflect {p a : ℕ} [Fact p.Prime] (ha : 0 < a) (hp : a < p) :
    Cong p 2 (1 / ((p - a : ℕ) : ℚ) ^ 2)
      (1 / (a : ℚ) ^ 2 + 2 * (p : ℚ) / (a : ℚ) ^ 3) := by
  have he : ((p - a : ℕ) : ℚ) = -((a : ℚ) - p) := by rw [Nat.cast_sub (le_of_lt hp), neg_sub]
  have hI : ((a : ℚ) - p)⁻¹ ∈ integralRat p := by
    have h : (a : ℚ) - p = -((p - a : ℕ) : ℚ) := by rw [he, neg_neg]
    rw [h, inv_neg]
    exact (integralRat p).neg_mem (integralRat_inv_of_lt (by omega) (by omega))
  have h0 : (a : ℚ) - p ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne)
  rw [he, neg_sq]
  exact inverse_square_sub (integralRat_nat a) (by exact_mod_cast ha.ne') h0
    (integralRat_inv_of_lt ha hp) hI

private lemma reciprocal_sum_full {p m : ℕ} [Fact p.Prime]
    (hp : p = 2 * m + 1) (h5 : 5 ≤ p) :
    Cong p 3 (harmonic 1 (p - 1)) (-(p : ℚ) ^ 2 * bernoulli (p - 3) / 3) := by
  let H := harmonic 1 (p - 1)
  let B := bernoulli (p - 3)
  have href : Cong p 3 H (-H - (p : ℚ) * harmonic 2 (p - 1) - (p : ℚ) ^ 2 * harmonic 3 (p - 1)) := by
    have hs := Cong.sum (s := range (p - 1)) (fun k hk ↦
      inverse_reflect_third_order (p := p) (a := k + 1) (by omega) (by
        have := mem_range.mp hk
        omega))
    convert hs using 1
    · simpa only [pow_one] using harmonic_reflect_all 1 p
    · simp only [H, harmonic, pow_one, sum_sub_distrib, sum_neg_distrib, div_eq_mul_inv, mul_assoc,
        ← mul_sum, one_mul]
  have h2 := (reciprocal_squares_full hp h5).mul_prime_pow 1
  rw [pow_one] at h2
  have h3 := (reciprocal_cubes_full hp h5).mul_prime_pow 2
  rw [mul_zero] at h3
  have h := href.trans (((Cong.refl (-H)).sub h2).sub h3)
  have h' : Cong p 3 (2 * H) (-2 / 3 * (p : ℚ) ^ 2 * B) := by
    convert h.add (Cong.refl H) using 1 <;> (try dsimp only [B]) <;> ring
  have h2i : (2 : ℚ)⁻¹ ∈ integralRat p :=
    integralRat_inv_of_lt (p := p) (a := 2) (by omega) (by omega)
  convert h'.mul_div h2i using 1 <;> dsimp only [H, B] <;> ring

private lemma reciprocal_squares_half {p m : ℕ} [Fact p.Prime]
    (hp : p = 2 * m + 1) (h5 : 5 ≤ p) :
    Cong p 2 (harmonic 2 m) (7 / 3 * (p : ℚ) * bernoulli (p - 3)) := by
  let B := bernoulli (p - 3)
  let H := harmonic 2 m
  have hU : Cong p 2 (upperHarmonic 2 m) (H + 2 * (p : ℚ) * harmonic 3 m) := by
    have hs := Cong.sum (s := range m) (fun k hk ↦
      inverse_square_reflect (p := p) (a := k + 1) (by omega) (by
        have := mem_range.mp hk
        omega))
    convert hs using 1
    · exact upper_harmonic_reflect hp 2
    · simp only [H, harmonic, sum_add_distrib, div_eq_mul_inv, mul_assoc, ← mul_sum, one_mul]
  have h := (Cong.refl H).add hU
  have hH : Cong p 2 (harmonic 2 (p - 1)) (2 * H + 2 * (p : ℚ) * harmonic 3 m) := by
    rw [harmonic_split hp 2]
    convert h using 1 <;> ring
  have h3 := ((reciprocal_cubes_half hp h5).mul_prime_pow 1).mul_left (integralRat_nat 2)
  have h' : Cong p 2 (harmonic 2 (p - 1)) (2 * H - 4 * (p : ℚ) * B) := by
    refine hH.trans ?_
    convert (Cong.refl (2 * H)).add h3 using 1 <;> simp only [B, pow_one] <;> ring
  have h2' := h'.symm.trans (reciprocal_squares_full hp h5)
  have h2i : (2 : ℚ)⁻¹ ∈ integralRat p :=
    integralRat_inv_of_lt (p := p) (a := 2) (by omega) (by omega)
  convert (h2'.add (Cong.refl (4 * (p : ℚ) * B))).mul_div h2i using 1 <;>
    dsimp only [H, B] <;> ring

private def logThree (x : ℚ) : ℚ := x - x ^ 2 / 2 + x ^ 3 / 3

private lemma log_three_mul {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) {a b : ℚ}
    (ha : a ∈ integralRat p) (hb : b ∈ integralRat p) :
    Cong p 4 (logThree ((1 + (p : ℚ) * a) * (1 + (p : ℚ) * b) - 1))
      (logThree ((p : ℚ) * a) + logThree ((p : ℚ) * b)) := by
  let R := integralRat p
  have h2 : (2 : ℚ)⁻¹ ∈ R :=
    integralRat_inv_of_lt (p := p) (a := 2) (by omega) (by omega)
  have h3 : (3 : ℚ)⁻¹ ∈ R :=
    integralRat_inv_of_lt (p := p) (a := 3) (by omega) (by omega)
  have h6 : (6 : ℚ)⁻¹ ∈ R := by
    convert R.mul_mem h2 h3 using 1 <;> norm_num
  apply Cong.of_error (t := a * b *
    (2 * a ^ 2 * b ^ 2 * (p : ℚ) ^ 2 + 6 * a ^ 2 * b * p + 6 * a ^ 2 +
      6 * a * b ^ 2 * p + 9 * a * b + 6 * b ^ 2) / 6)
  · unfold logThree
    ring
  · rw [div_eq_mul_inv]
    apply R.mul_mem _ h6
    apply R.mul_mem (R.mul_mem ha hb)
    apply_rules [R.add_mem, R.mul_mem, R.pow_mem, ha, hb, integralRat_nat]

private lemma first_order_product {p : ℕ} [Fact p.Prime] {ι : Type*} {s : Finset ι}
    {a : ι → ℚ} (ha : ∀ j ∈ s, a j ∈ integralRat p) :
    Cong p 1 (∏ j ∈ s, (1 + (p : ℚ) * a j)) 1 := by
  have h : Cong p 1 (∏ j ∈ s, (1 + (p : ℚ) * a j)) (∏ _j ∈ s, (1 : ℚ)) := by
    apply Cong.prod (fun _ _ ↦ (integralRat p).one_mem)
    intro j hj
    exact Cong.of_error (t := a j) (by rw [pow_one, add_sub_cancel_left]) (ha j hj)
  simpa using h

private lemma log_three_product {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p)
    {ι : Type*} {s : Finset ι} {a : ι → ℚ} (ha : ∀ j ∈ s, a j ∈ integralRat p) :
    Cong p 4 (logThree ((∏ j ∈ s, (1 + (p : ℚ) * a j)) - 1))
      (∑ j ∈ s, logThree ((p : ℚ) * a j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logThree, Cong.refl]
  | insert i s his ih =>
    have hi := ha i (mem_insert_self _ _)
    have hs : ∀ j ∈ s, a j ∈ integralRat p := fun j hj ↦ ha j (mem_insert_of_mem hj)
    let T := ∏ j ∈ s, (1 + (p : ℚ) * a j)
    let b := (T - 1) / (p : ℚ)
    have hb : b ∈ integralRat p :=
      by simpa only [Cong, pow_one, b, T] using first_order_product hs
    have hp0 := prime_cast_ne_zero (p := p)
    have ht : (p : ℚ) * b = T - 1 := by
      dsimp only [b]
      rw [mul_comm, div_mul_cancel₀ _ hp0]
    have h := log_three_mul h5 hi hb
    rw [ht, show 1 + (T - 1) = T by ring] at h
    rw [prod_insert his, sum_insert his]
    exact h.trans ((Cong.refl _).add (ih hs))

private lemma log_terms_sum (p n : ℕ) (c : ℚ) :
    (∑ k ∈ range n, logThree ((p : ℚ) * (c / ((k + 1 : ℕ) : ℚ)))) =
      ((p : ℚ) * c) * harmonic 1 n -
      ((p : ℚ) * c) ^ 2 / 2 * harmonic 2 n +
      ((p : ℚ) * c) ^ 3 / 3 * harmonic 3 n := by
  unfold harmonic
  rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  unfold logThree
  rw [pow_one]
  have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp [hk]
  <;> ring

private lemma log_three_harmonic {p m : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) (hm : m < p)
    {c : ℚ} (hc : c ∈ integralRat p) :
    Cong p 4 (logThree ((∏ k ∈ range m, (1 + (p : ℚ) * (c / ((k + 1 : ℕ) : ℚ)))) - 1))
      (((p : ℚ) * c) * harmonic 1 m -
        ((p : ℚ) * c) ^ 2 / 2 * harmonic 2 m +
        ((p : ℚ) * c) ^ 3 / 3 * harmonic 3 m) := by
  rw [← log_terms_sum]
  apply log_three_product h5
  intro k hk
  have hk' := mem_range.mp hk
  rw [div_eq_mul_inv]
  exact (integralRat p).mul_mem hc (integralRat_inv_of_lt (by omega) (by omega))

private lemma rise_succ (a : ℚ) (n : ℕ) :
    rise a (n + 1) = rise a n * (a + n) := by
  simp only [rise, Finset.prod_range_succ]

private lemma half_sub_ne_zero (n j : ℕ) : (n : ℚ) - j - 1 / 2 ≠ 0 := by
  intro h
  have h' : 2 * (n : ℚ) = 2 * (j : ℚ) + 1 := by linarith
  have h'' : 2 * (n : ℤ) = 2 * (j : ℤ) + 1 := by exact_mod_cast h'
  omega

private lemma sum_recurrence
    (f G : ℕ → ℕ → ℚ) (hzero : ∀ n j, n < j → f n j = 0)
    (a b c : ℕ → ℚ)
    (hstep : ∀ n j, j < n + 3 →
      a n * f (n + 2) j - b n * f (n + 1) j - c n * f n j =
        G n (j + 1) - G n j)
    (hend : ∀ n, G n (n + 3) = G n 0) (n : ℕ) :
    a n * (∑ j ∈ range (n + 3), f (n + 2) j) =
      b n * (∑ j ∈ range (n + 2), f (n + 1) j) +
      c n * (∑ j ∈ range (n + 1), f n j) := by
  have hs : (∑ j ∈ range (n + 3),
      (a n * f (n + 2) j - b n * f (n + 1) j - c n * f n j)) = 0 := calc
    _ = ∑ j ∈ range (n + 3), (G n (j + 1) - G n j) :=
      sum_congr rfl (fun j hj ↦ hstep n j (mem_range.mp hj))
    _ = 0 := by rw [sum_range_sub, hend, sub_self]
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hs
  have hb : (∑ j ∈ range (n + 3), f (n + 1) j) = ∑ j ∈ range (n + 2), f (n + 1) j := by
    rw [sum_range_succ, hzero _ _ (by omega), add_zero]
  have hc : (∑ j ∈ range (n + 3), f n j) = ∑ j ∈ range (n + 1), f n j := by
    rw [sum_range_succ, sum_range_succ, hzero _ _ (by omega), hzero _ _ (by omega), add_zero, add_zero]
  rw [hb, hc] at hs
  linarith

private lemma choose_cast_top (n j : ℕ) :
    (n.choose j : ℚ) = (n + 1).choose j * ((n : ℚ) + 1 - j) / ((n : ℚ) + 1) := by
  by_cases hj : j ≤ n + 1
  · have h := congrArg (fun k : ℕ ↦ (k : ℚ)) (Nat.choose_mul_succ_eq n j)
    push_cast [Nat.cast_sub hj] at h
    have hn : (n : ℚ) + 1 ≠ 0 := by positivity
    exact (eq_div_iff hn).mpr h
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < j),
      Nat.choose_eq_zero_of_lt (by omega : n + 1 < j)]
    simp

private lemma choose_cast_right (n j : ℕ) :
    (n.choose (j + 1) : ℚ) = n.choose j * ((n : ℚ) - j) / ((j : ℚ) + 1) := by
  by_cases hj : j ≤ n
  · have h := congrArg (fun k : ℕ ↦ (k : ℚ)) (Nat.choose_succ_right_eq n j)
    push_cast [Nat.cast_sub hj] at h
    have hj' : (j : ℚ) + 1 ≠ 0 := by positivity
    exact (eq_div_iff hj').mpr h
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < j),
      Nat.choose_eq_zero_of_lt (by omega : n < j + 1)]
    simp

private def recWeight (N : ℚ) : ℚ := 7 * (N - 1) * N + 2

private def cubeCertificate (N x : ℚ) : ℚ :=
  x ^ 3 * (-14 * N ^ 3 + 27 * N ^ 2 * x + 10 * N ^ 2 - 18 * N * x ^ 2 -
    15 * N * x + 4 * x ^ 3 + 6 * x ^ 2) / (N ^ 3 * (N - 1))

private lemma franel_recurrence (n : ℕ) :
    ((n : ℚ) + 2) ^ 2 * franel (n + 2) =
      recWeight ((n : ℚ) + 2) * franel (n + 1) + 8 * ((n : ℚ) + 1) ^ 2 * franel n := by
  let f (n j : ℕ) : ℚ := (n.choose j : ℚ) ^ 3
  let G (n j : ℕ) : ℚ := cubeCertificate ((n : ℚ) + 2) j * f (n + 2) j
  have hz (n j : ℕ) (h : n < j) : f n j = 0 := by simp [f, Nat.choose_eq_zero_of_lt h]
  have hs (n j : ℕ) (_ : j < n + 3) :
      ((n : ℚ) + 2) ^ 2 * f (n + 2) j - recWeight ((n : ℚ) + 2) * f (n + 1) j -
        (8 * ((n : ℚ) + 1) ^ 2) * f n j = G n (j + 1) - G n j := by
    dsimp only [G, f, cubeCertificate, recWeight]
    rw [choose_cast_right (n + 2) j, choose_cast_top n j, choose_cast_top (n + 1) j]
    push_cast
    have h₁ : (n : ℚ) + 1 ≠ 0 := by positivity
    have h₂ : (n : ℚ) + 1 + 1 ≠ 0 := by positivity
    have h₃ : (n : ℚ) + 2 ≠ 0 := by positivity
    have h₄ : (j : ℚ) + 1 ≠ 0 := by positivity
    have h₅ : (n : ℚ) + 2 - 1 = (n : ℚ) + 1 := by ring
    rw [h₅, show (n : ℚ) + 1 + 1 = (n : ℚ) + 2 by ring]
    field_simp [h₁, h₃, h₄]
    <;> ring
  have he (n : ℕ) : G n (n + 3) = G n 0 := by
    simp [G, cubeCertificate, hz _ _ (by omega : n + 2 < n + 3)]
  unfold franel
  push_cast
  exact sum_recurrence f G hz (fun n ↦ ((n : ℚ) + 2) ^ 2)
    (fun n ↦ recWeight ((n : ℚ) + 2)) (fun n ↦ 8 * ((n : ℚ) + 1) ^ 2) hs he n

private lemma central_cast_succ (j : ℕ) :
    (central (j + 1) : ℚ) = 2 * (2 * (j : ℚ) + 1) * central j / ((j : ℚ) + 1) := by
  have h := congrArg (fun k : ℕ ↦ (k : ℚ)) (Nat.succ_mul_centralBinom_succ j)
  change (((j + 1) * central (j + 1) : ℕ) : ℚ) =
    ((2 * (2 * j + 1) * central j : ℕ) : ℚ) at h
  push_cast at h
  exact (eq_div_iff (by positivity)).mpr (by simpa [mul_comm] using h)

private lemma kernel_top (n j : ℕ) :
    franelKernel n j = ((n : ℚ) + 1) * ((n : ℚ) + 1 - 2 * j) /
      ((n : ℚ) + 1 - j - 1 / 2) ^ 2 * franelKernel (n + 1) j := by
  by_cases h : 2 * j ≤ n
  · have h' : 2 * j ≤ n + 1 := by omega
    have hnj : j ≤ n := by omega
    have hcal : (n : ℚ) + 1 - j - 1 / 2 ≠ 0 := by
      exact_mod_cast half_sub_ne_zero (n + 1) j
    simp only [franelKernel, if_pos h, if_pos h',
      show n + 1 - j = (n - j) + 1 by omega,
      show n + 1 - 2 * j = (n - 2 * j) + 1 by omega, rise_succ, Nat.factorial_succ]
    push_cast [Nat.cast_sub h, Nat.cast_sub hnj]
    have ht : 1 / 2 + ((n : ℚ) - j) = (n : ℚ) + 1 - j - 1 / 2 := by ring
    have hm : (n : ℚ) - 2 * (j : ℚ) + 1 = (n : ℚ) + 1 - 2 * j := by ring
    rw [ht, hm]
    set A := (n : ℚ) + 1 - j - 1 / 2
    set B := (n : ℚ) + 1 - 2 * j with hB
    have hBn : 0 < B := by
      have hh : (2 : ℚ) * (j : ℚ) ≤ n := by exact_mod_cast h
      rw [hB]
      linarith
    field_simp [Nat.factorial_ne_zero, hcal, hBn.ne']
    <;> ring
  · by_cases h' : 2 * j ≤ n + 1
    · have hq : (n : ℚ) + 1 = 2 * (j : ℚ) := by
        exact_mod_cast (show n + 1 = 2 * j by omega)
      simp [franelKernel, h, hq]
    · simp [franelKernel, h, h']

private lemma kernel_right (n j : ℕ) :
    franelKernel n (j + 1) =
      (((j : ℚ) + 1 / 2) * ((n : ℚ) - 2 * j) * ((n : ℚ) - 2 * j - 1)) /
      (4 * ((j : ℚ) + 1) * ((n : ℚ) - j - 1 / 2) ^ 2) * franelKernel n j := by
  by_cases h : 2 * (j + 1) ≤ n
  · have h' : 2 * j ≤ n := by omega
    have hj : j + 1 ≤ n := by omega
    have hcal := half_sub_ne_zero n j
    simp only [franelKernel, if_pos h, if_pos h', central_cast_succ, pow_succ (16 : ℚ) j]
    nth_rw 1 [show n - j = (n - (j + 1)) + 1 by omega]
    rw [show n - 2 * j = ((n - 2 * (j + 1)) + 1) + 1 by omega]
    simp only [rise_succ, Nat.factorial_succ]
    push_cast [Nat.cast_sub h, Nat.cast_sub hj]
    have ht : 1 / 2 + ((n : ℚ) - ((j : ℚ) + 1)) = (n : ℚ) - j - 1 / 2 := by ring
    have h₁ : (n : ℚ) - 2 * ((j : ℚ) + 1) + 1 = (n : ℚ) - 2 * j - 1 := by ring
    have h₂ : (n : ℚ) - 2 * ((j : ℚ) + 1) + 1 + 1 = (n : ℚ) - 2 * j := by ring
    rw [ht, h₂, h₁]
    set A := (n : ℚ) - j - 1 / 2
    set B := (n : ℚ) - 2 * j with hB
    have hBn : 1 < B := by
      have hh : (2 : ℚ) * ((j : ℚ) + 1) ≤ n := by exact_mod_cast h
      rw [hB]
      linarith
    have hB₁ : 0 < B - 1 := sub_pos.mpr hBn
    have hB₀ : 0 < B := by linarith
    have hj0 : (j : ℚ) + 1 ≠ 0 := by positivity
    field_simp [Nat.factorial_ne_zero, hcal, hB₁.ne', hB₀.ne', hj0]
    <;> ring
  · by_cases h' : 2 * j ≤ n
    · rcases (show n = 2 * j ∨ n = 2 * j + 1 by omega) with hn | hn
      · have hq : (n : ℚ) = 2 * (j : ℚ) := by exact_mod_cast hn
        simp [franelKernel, h, hq]
      · have hq : (n : ℚ) - 2 * (j : ℚ) - 1 = 0 := by exact_mod_cast (show (n : ℤ) - 2 * (j : ℤ) - 1 = 0 by omega)
        simp [franelKernel, h, hq]
    · simp [franelKernel, h, h']

private def kernelCertificate (N x : ℚ) : ℚ :=
  2 * N * x * (2 * x - 1) * (-3 * N + 2 * x + 2) / (N - x - 1 / 2) ^ 2

private lemma kernel_recurrence (n : ℕ) :
    (8 * ((n : ℚ) + 2) ^ 2) * (∑ j ∈ range (n + 3), franelKernel (n + 2) j) =
      recWeight ((n : ℚ) + 2) * (∑ j ∈ range (n + 2), franelKernel (n + 1) j) +
        ((n : ℚ) + 1) ^ 2 * (∑ j ∈ range (n + 1), franelKernel n j) := by
  let G (n j : ℕ) : ℚ := kernelCertificate ((n : ℚ) + 2) j * franelKernel (n + 2) j
  have hz (n j : ℕ) (h : n < j) : franelKernel n j = 0 := by
    simp [franelKernel, show ¬2 * j ≤ n by omega]
  have hs (n j : ℕ) (_ : j < n + 3) :
      (8 * ((n : ℚ) + 2) ^ 2) * franelKernel (n + 2) j -
        recWeight ((n : ℚ) + 2) * franelKernel (n + 1) j -
        ((n : ℚ) + 1) ^ 2 * franelKernel n j = G n (j + 1) - G n j := by
    dsimp only [G, kernelCertificate, recWeight]
    rw [kernel_right (n + 2) j, kernel_top n j, kernel_top (n + 1) j]
    push_cast
    have h₁ : ((n : ℚ) + 1 - j - 1 / 2) ≠ 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using half_sub_ne_zero (n + 1) j
    have h₂ : ((n : ℚ) + 1 + 1 - j - 1 / 2) ≠ 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using half_sub_ne_zero (n + 1 + 1) j
    have h₃ : ((n : ℚ) + 2 - j - 1 / 2) ≠ 0 := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using half_sub_ne_zero (n + 2) j
    have h₄ : ((n : ℚ) + 2 - ((j : ℚ) + 1) - 1 / 2) ≠ 0 := by
      have h := h₁
      convert h using 1 <;> ring
    have h₅ : (j : ℚ) + 1 ≠ 0 := by positivity
    rw [show (n : ℚ) + 1 + 1 = (n : ℚ) + 2 by ring,
      show (n : ℚ) + 2 - ((j : ℚ) + 1) - 1 / 2 = (n : ℚ) + 1 - j - 1 / 2 by ring]
    set A := (n : ℚ) + 2 - j - 1 / 2
    set B := (n : ℚ) + 1 - j - 1 / 2
    field_simp [h₁, h₃, h₅]
    dsimp only [A, B]
    ring
  have he (n : ℕ) : G n (n + 3) = G n 0 := by
    simp [G, kernelCertificate, hz _ _ (by omega : n + 2 < n + 3)]
  exact sum_recurrence franelKernel G hz (fun n ↦ 8 * ((n : ℚ) + 2) ^ 2)
    (fun n ↦ recWeight ((n : ℚ) + 2)) (fun n ↦ ((n : ℚ) + 1) ^ 2) hs he n

-- Sun's transform in the factorial form of Mao (2.3).
private lemma franel_transform (n : ℕ) :
    (franel n : ℚ) / 8 ^ n = ∑ j ∈ range (n + 1), franelKernel n j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · norm_num [franel, franelKernel, rise, central]
    · norm_num [franel, franelKernel, rise, central, sum_range_succ]
    · have h₁ := ih (n + 1) (by omega)
      have h₀ := ih n (by omega)
      have hc := kernel_recurrence n
      rw [← h₁, ← h₀] at hc
      have hf := franel_recurrence n
      have hw : (8 : ℚ) ^ n ≠ 0 := by positivity
      have hN : (n : ℚ) + 2 ≠ 0 := by positivity
      apply (mul_right_inj' (show 8 * ((n : ℚ) + 2) ^ 2 ≠ 0 by positivity)).mp
      rw [hc, pow_succ (8 : ℚ) (n + 1), pow_succ (8 : ℚ) n]
      rw [show 8 * ((n : ℚ) + 2) ^ 2 * ((franel (n + 2) : ℚ) / (8 ^ n * 8 * 8)) =
          (((n : ℚ) + 2) ^ 2 * (franel (n + 2) : ℚ)) / (8 ^ n * 8) by field_simp <;> ring, hf]
      field_simp
      <;> ring

private def columnBoundary (j t : ℕ) : ℚ :=
  (central j : ℚ) / 16 ^ j * ((t : ℚ) * rise (1 / 2) (t + j) ^ 2) /
    ((t.factorial : ℚ) * (t + 2 * j).factorial)

private lemma column_step (j t : ℕ) :
    ((j : ℚ) + 1 / 2) ^ 2 *
      (franelKernel (2 * j + t) j / (2 * (j : ℚ) + t + 1)) =
      columnBoundary j (t + 1) - columnBoundary j t := by
  rw [franelKernel, if_pos (by omega : 2 * j ≤ 2 * j + t),
    show 2 * j + t - j = t + j by omega, show 2 * j + t - 2 * j = t by omega]
  unfold columnBoundary
  rw [show t + 1 + j = (t + j) + 1 by omega, show t + 1 + 2 * j = (t + 2 * j) + 1 by omega,
    show 2 * j + t = t + 2 * j by omega, rise_succ]
  simp only [Nat.factorial_succ]
  push_cast
  have h₁ : (t : ℚ) + 2 * (j : ℚ) + 1 ≠ 0 := by positivity
  have h₂ : 2 * (j : ℚ) + t + 1 ≠ 0 := by positivity
  have h₃ : (t : ℚ) + 1 ≠ 0 := by positivity
  field_simp [Nat.factorial_ne_zero, h₁, h₂, h₃]
  <;> ring

private lemma sum_kernel_column (j t : ℕ) :
    (∑ k ∈ range t, franelKernel (2 * j + k) j / (2 * (j : ℚ) + k + 1)) =
      columnBoundary j t / ((j : ℚ) + 1 / 2) ^ 2 := by
  have h0 : columnBoundary j 0 = 0 := by simp [columnBoundary]
  have hden : ((j : ℚ) + 1 / 2) ^ 2 ≠ 0 := by positivity
  apply (eq_div_iff hden).mpr
  rw [mul_comm, mul_sum]
  simp_rw [column_step]
  rw [sum_range_sub, h0, sub_zero]

private lemma sum_first_term (m : ℕ) :
    firstSum (2 * m + 1) =
      ∑ n ∈ range (2 * m), ((franel n : ℚ) / 8 ^ n) / ((n : ℚ) + 1) := by
  have hcc : Icc 1 (2 * m + 1 - 1) = Ico 1 (2 * m + 1) := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  rw [firstSum, hcc, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [show 1 + n - 1 = n by omega, Nat.cast_add, Nat.cast_one, div_div]
  ring

-- Mao's Lemma 2.1 after cancellation of the binomial coefficients.
private lemma first_sum_endpoint (m : ℕ) :
    firstSum (2 * m + 1) = ∑ j ∈ range m, endpoint m j := by
  rw [sum_first_term]
  simp_rw [franel_transform, sum_div]
  have hext :
      (∑ n ∈ range (2 * m), ∑ j ∈ range (n + 1), franelKernel n j / ((n : ℚ) + 1)) =
        ∑ n ∈ range (2 * m), ∑ j ∈ range (2 * m), franelKernel n j / ((n : ℚ) + 1) := by
    refine sum_congr rfl fun n hn ↦ sum_subset (range_mono (by simpa using hn)) ?_
    intro j _ hj
    simp only [mem_range, not_lt] at hj
    simp [franelKernel, show ¬2 * j ≤ n by omega]
  rw [hext, sum_comm]
  have hrestrict :
      (∑ j ∈ range m, ∑ n ∈ range (2 * m), franelKernel n j / ((n : ℚ) + 1)) =
        ∑ j ∈ range (2 * m), ∑ n ∈ range (2 * m), franelKernel n j / ((n : ℚ) + 1) := by
    refine sum_subset (range_mono (by omega)) fun j _ hj ↦ ?_
    simp only [mem_range, not_lt] at hj
    refine sum_eq_zero fun n hn ↦ ?_
    have := mem_range.mp hn
    simp [franelKernel, show ¬2 * j ≤ n by omega]
  rw [← hrestrict]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjm := mem_range.mp hj
  have hcol :
      (∑ n ∈ Ico (2 * j) (2 * m), franelKernel n j / ((n : ℚ) + 1)) =
        ∑ n ∈ range (2 * m), franelKernel n j / ((n : ℚ) + 1) := by
    refine sum_subset (fun n hn ↦ mem_range.mpr (mem_Ico.mp hn).2) fun n hn hne ↦ ?_
    have h : ¬2 * j ≤ n := fun h ↦ hne (mem_Ico.mpr ⟨h, mem_range.mp hn⟩)
    simp [franelKernel, h]
  rw [← hcol, sum_Ico_eq_sum_range]
  push_cast
  rw [sum_kernel_column, columnBoundary, endpoint]
  rw [show (2 * m - 2 * j) + j = 2 * m - j by omega,
    show (2 * m - 2 * j) + 2 * j = 2 * m by omega]
  have hf : (2 * m - 2 * j).factorial = (2 * m - 2 * j) * (2 * m - 1 - 2 * j).factorial := by
    have h : 2 * m - 2 * j = (2 * m - 1 - 2 * j) + 1 := by omega
    exact (congrArg Nat.factorial h).trans (by rw [Nat.factorial_succ, ← h])
  rw [hf, Nat.cast_mul]
  have ht : ((2 * m - 2 * j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h₂ : (2 * (j : ℚ) + 1) ≠ 0 := by positivity
  have h₃ : (j : ℚ) + 1 / 2 ≠ 0 := by positivity
  field_simp [Nat.factorial_ne_zero, ht, h₂, h₃]
  <;> ring

private lemma rise_add (a : ℚ) (n r : ℕ) :
    rise a (n + r) = rise a n * rise (a + n) r := by
  unfold rise
  rw [prod_range_add]
  congr 1
  refine prod_congr rfl fun j _ ↦ ?_
  push_cast
  ring

private lemma rise_one (n : ℕ) : rise 1 n = (n.factorial : ℚ) := by
  induction n with
  | zero => simp [rise]
  | succ n ih => rw [rise_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring

private lemma rise_half_exact (n : ℕ) :
    rise (1 / 2) n = ((central n : ℚ) / 4 ^ n) * n.factorial := by
  induction n with
  | zero => norm_num [rise, central]
  | succ n ih =>
    rw [rise_succ, ih, central_cast_succ, Nat.factorial_succ, pow_succ]
    push_cast
    have h : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp [h]
    <;> ring

private lemma rise_neg_nat (m j : ℕ) (hj : j ≤ m) :
    rise (-(m : ℚ)) j = (-1 : ℚ) ^ j * m.choose j * j.factorial := by
  induction j with
  | zero => norm_num [rise]
  | succ j ih =>
    rw [rise_succ, ih (by omega), choose_cast_right, Nat.factorial_succ, pow_succ]
    push_cast
    have h : (j : ℚ) + 1 ≠ 0 := by positivity
    field_simp [h]
    <;> ring

private lemma rise_cong {p n : ℕ} [Fact p.Prime] {a b : ℚ} (h : Cong p n a b)
    (hb : b ∈ integralRat p) (j : ℕ) : Cong p n (rise a j) (rise b j) :=
  Cong.prod (fun i _ ↦ (integralRat p).add_mem hb (integralRat_nat i))
    (fun i _ ↦ h.add (Cong.refl (i : ℚ)))

private lemma central_factorial (m : ℕ) :
    (central m : ℚ) * (m.factorial : ℚ) ^ 2 = ((2 * m).factorial : ℚ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
  rw [show 2 * m - m = m by omega] at h
  exact_mod_cast (show central m * m.factorial ^ 2 = (2 * m).factorial by
    rw [pow_two, ← mul_assoc]
    exact h)

private lemma product_shift (u : ℚ) (m : ℕ) :
    (∏ k ∈ range m, (1 + u / ((k + 1 : ℕ) : ℚ))) = rise (1 + u) m / (m.factorial : ℚ) := by
  unfold rise
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, ← prod_div_distrib]
  refine prod_congr rfl fun k _ ↦ ?_
  push_cast
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hk]
  <;> ring

private lemma rise_reflect_half (m : ℕ) :
    rise (1 / 2 - (m : ℚ)) m = (-1 : ℚ) ^ m * rise (1 / 2) m := by
  unfold rise
  rw [← prod_range_reflect (fun k ↦ 1 / 2 - (m : ℚ) + (k : ℚ)) m]
  calc
    _ = ∏ k ∈ range m, (-1 : ℚ) * (1 / 2 + (k : ℚ)) := by
      refine prod_congr rfl fun k hk ↦ ?_
      have h := mem_range.mp hk
      rw [show m - 1 - k = m - (k + 1) by omega, Nat.cast_sub (by omega : k + 1 ≤ m)]
      push_cast
      ring
    _ = _ := by rw [prod_mul_distrib, prod_const, card_range]

private lemma fermatQuotient_integral {p : ℕ} [Fact p.Prime] (h2 : 2 < p) :
    fermatQuotient p ∈ integralRat p := by
  have h := fermat_rat (p := p) (a := 2) (by omega) h2
  simpa only [Cong, pow_one, fermatQuotient, Nat.cast_ofNat] using h

private lemma fermatQuotient_eq {p : ℕ} [Fact p.Prime] :
    (2 : ℚ) ^ (p - 1) = 1 + (p : ℚ) * fermatQuotient p := by
  have hp0 := prime_cast_ne_zero (p := p)
  unfold fermatQuotient
  field_simp
  <;> ring

private lemma reciprocal_sum_half {p m : ℕ} [Fact p.Prime]
    (hp : p = 2 * m + 1) (h5 : 5 ≤ p) :
    Cong p 3 (harmonic 1 m)
      (-2 * fermatQuotient p + (p : ℚ) * fermatQuotient p ^ 2 -
        2 / 3 * (p : ℚ) ^ 2 * fermatQuotient p ^ 3 - 7 / 12 * (p : ℚ) ^ 2 * bernoulli (p - 3)) := by
  let R := integralRat p
  let q := fermatQuotient p
  let H := harmonic 1 m
  let H₂ := harmonic 2 m
  let H₃ := harmonic 3 m
  let B := bernoulli (p - 3)
  let T := ∏ k ∈ range m, (1 + (p : ℚ) * (-1 / ((k + 1 : ℕ) : ℚ)))
  let A := ∏ k ∈ range m, (1 + (p : ℚ) * ((-1 / 2) / ((k + 1 : ℕ) : ℚ)))
  have hpq : (p : ℚ) = 2 * (m : ℚ) + 1 := by exact_mod_cast hp
  have hm : m < p := by omega
  have hf0 : (m.factorial : ℚ) ≠ 0 := by positivity
  have hT : T = (-1 : ℚ) ^ m * central m := by
    dsimp only [T]
    simp_rw [← mul_div_assoc, mul_neg_one]
    rw [product_shift, show (1 : ℚ) + -(p : ℚ) = -((2 * m : ℕ) : ℚ) by
      rw [hpq]; push_cast; ring, rise_neg_nat _ m (by omega), mul_div_cancel_right₀ _ hf0, central]
  have hA : A = (-1 : ℚ) ^ m * ((central m : ℚ) / 4 ^ m) := by
    dsimp only [A]
    simp_rw [← mul_div_assoc]
    rw [product_shift, show (1 : ℚ) + (p : ℚ) * (-1) / 2 = 1 / 2 - m by rw [hpq]; ring,
      rise_reflect_half, rise_half_exact]
    rw [← mul_assoc, mul_div_cancel_right₀ _ hf0, mul_div_assoc]
  have hU : (2 : ℚ) ^ (p - 1) = 4 ^ m := by
    rw [show p - 1 = 2 * m by omega, pow_mul]
    norm_num
  have hTA : (1 + (p : ℚ) * q) * A = T := by
    rw [← fermatQuotient_eq, hU, hA, hT]
    field_simp
  have hminus1 : (-1 : ℚ) ∈ R := R.neg_mem R.one_mem
  have h2i : (2 : ℚ)⁻¹ ∈ R := integralRat_inv_of_lt (a := 2) (by omega) (by omega)
  have hhalf : (-1 / 2 : ℚ) ∈ R := R.mul_mem hminus1 h2i
  let b := (A - 1) / (p : ℚ)
  have hb : b ∈ R := by
    have h := first_order_product (p := p) (s := range m)
      (a := fun k ↦ (-1 / 2) / ((k + 1 : ℕ) : ℚ)) (fun k hk ↦ by
        have := mem_range.mp hk
        rw [div_eq_mul_inv]
        exact R.mul_mem hhalf (integralRat_inv_of_lt (by omega) (by omega)))
    simpa only [Cong, pow_one, b, A] using h
  have hp0 := prime_cast_ne_zero (p := p)
  have hb' : (p : ℚ) * b = A - 1 := by
    dsimp only [b]
    rw [mul_comm, div_mul_cancel₀ _ hp0]
  have hL := log_three_mul h5 (fermatQuotient_integral (p := p) (by omega)) hb
  rw [hb', show 1 + (A - 1) = A by ring, hTA] at hL
  have hTlog : Cong p 4 (logThree (T - 1))
      (-(p : ℚ) * H - (p : ℚ) ^ 2 / 2 * H₂ - (p : ℚ) ^ 3 / 3 * H₃) := by
    convert log_three_harmonic h5 hm hminus1 using 1 <;> ring
  have hAlog : Cong p 4 (logThree (A - 1))
      (-(p : ℚ) / 2 * H - (p : ℚ) ^ 2 / 8 * H₂ - (p : ℚ) ^ 3 / 24 * H₃) := by
    convert log_three_harmonic h5 hm hhalf using 1 <;> ring
  have hL' := hTlog.symm.trans (hL.trans ((Cong.refl (logThree ((p : ℚ) * q))).add hAlog))
  have hMain : Cong p 3 (-1 / 2 * H - 3 / 8 * (p : ℚ) * H₂ - 7 / 24 * (p : ℚ) ^ 2 * H₃)
      (q - (p : ℚ) * q ^ 2 / 2 + (p : ℚ) ^ 2 * q ^ 3 / 3) := by
    apply Cong.of_mul_prime_pow (h := 1)
    convert hL'.sub (Cong.refl (-(p : ℚ) / 2 * H - (p : ℚ) ^ 2 / 8 * H₂ - (p : ℚ) ^ 3 / 24 * H₃))
      using 1 <;> simp only [logThree, pow_one] <;> ring
  have hM : Cong p 3 (-12 * H - 9 * (p : ℚ) * H₂ - 7 * (p : ℚ) ^ 2 * H₃)
      (24 * q - 12 * (p : ℚ) * q ^ 2 + 8 * (p : ℚ) ^ 2 * q ^ 3) := by
    convert hMain.mul_left (integralRat_nat 24) using 1 <;> ring
  have hsq := ((reciprocal_squares_half hp h5).mul_prime_pow 1).mul_left (integralRat_nat 9)
  have hcb := ((reciprocal_cubes_half hp h5).mul_prime_pow 2).mul_left (integralRat_nat 7)
  have h3I : (3 : ℚ)⁻¹ ∈ R :=
    integralRat_inv_of_lt (p := p) (a := 3) (by omega) (by omega)
  have h12 : (-12 : ℚ)⁻¹ ∈ R := by
    convert R.neg_mem (R.mul_mem (R.pow_mem h2i 2) h3I) using 1 <;> norm_num
  have hmod : Cong p 3 (-12 * H - 7 * (p : ℚ) ^ 2 * B)
      (24 * q - 12 * (p : ℚ) * q ^ 2 + 8 * (p : ℚ) ^ 2 * q ^ 3) := by
    refine Cong.trans ?_ hM
    apply Cong.symm
    convert ((Cong.refl (-12 * H)).sub hsq).sub hcb using 1 <;> simp only [H₂, H₃, B, pow_one] <;> ring
  convert (hmod.add (Cong.refl (7 * (p : ℚ) ^ 2 * B))).mul_div h12 using 1 <;>
    (try dsimp only [H, q, B]) <;> ring

private lemma rise_cast_nat (a n : ℕ) : rise (a : ℚ) n = (a.ascFactorial n : ℚ) := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise_succ, ih, Nat.ascFactorial_succ]
    push_cast
    ring

private lemma product_choose_add (p k : ℕ) :
    (∏ j ∈ range k, (1 + (p : ℚ) / ((j + 1 : ℕ) : ℚ))) = ((p + k).choose k : ℚ) := by
  rw [product_shift, add_comm (1 : ℚ), ← Nat.cast_succ, rise_cast_nat,
    Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm,
    mul_div_cancel_right₀ _ (by positivity)]

private lemma log_three_linear {p n : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) {x : ℚ}
    (hx : Cong p n x 0) : Cong p (n + n) (logThree x) x := by
  let R := integralRat p
  let a := x / (p : ℚ) ^ n
  have ha : a ∈ R := by simpa only [Cong, sub_zero, a] using hx
  have h : x = (p : ℚ) ^ n * a := by
    dsimp only [a]
    rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ (prime_cast_ne_zero (p := p)))]
  have h2i : (2 : ℚ)⁻¹ ∈ R := integralRat_inv_of_lt (a := 2) (by omega) (by omega)
  have h3i : (3 : ℚ)⁻¹ ∈ R := integralRat_inv_of_lt (a := 3) (by omega) (by omega)
  apply Cong.of_error (t := -(a ^ 2) / 2 + (p : ℚ) ^ n * a ^ 3 / 3)
  · conv_lhs => rw [h]
    rw [logThree, pow_add]
    ring
  · simp only [div_eq_mul_inv]
    exact R.add_mem (R.mul_mem (R.neg_mem (R.pow_mem ha 2)) h2i)
      (R.mul_mem (R.mul_mem (R.pow_mem (integralRat_nat p) n) (R.pow_mem ha 3)) h3i)

private lemma central_prime {p m : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1) (h5 : 5 ≤ p) :
    Cong p 4 (central p : ℚ) (2 - 4 / 3 * (p : ℚ) ^ 3 * bernoulli (p - 3)) := by
  let R := integralRat p
  let C : ℚ := ((2 * p - 1).choose (p - 1) : ℚ)
  let x := C - 1
  let B := bernoulli (p - 3)
  have hpp : p - 1 < p := by omega
  have hProd : (∏ j ∈ range (p - 1), (1 + (p : ℚ) * (1 / ((j + 1 : ℕ) : ℚ)))) = C := by
    simp_rw [← mul_div_assoc, mul_one]
    rw [product_choose_add, show p + (p - 1) = 2 * p - 1 by omega]
  have hx : Cong p 1 x 0 := by
    have h := first_order_product (p := p) (s := range (p - 1))
      (a := fun j ↦ 1 / ((j + 1 : ℕ) : ℚ)) (fun j hj ↦ by
        rw [one_div]
        have := mem_range.mp hj
        exact integralRat_inv_of_lt (by omega) (by omega))
    rw [hProd] at h
    simpa only [sub_self, x] using h.sub (Cong.refl 1)
  have hlog := log_three_harmonic h5 hpp (c := 1) R.one_mem
  rw [hProd, mul_one] at hlog
  have h2i : (2 : ℚ)⁻¹ ∈ R := integralRat_inv_of_lt (a := 2) (by omega) (by omega)
  have h3i : (3 : ℚ)⁻¹ ∈ R := integralRat_inv_of_lt (a := 3) (by omega) (by omega)
  have hfirst := (reciprocal_sum_full hp h5).mul_prime_pow 1
  have hsecond := ((reciprocal_squares_full hp h5).mul_prime_pow 2).mul_div h2i
  have hthird := ((reciprocal_cubes_full hp h5).mul_prime_pow 3).mul_div h3i
  have hmain : Cong p 4 (logThree x) (-2 / 3 * (p : ℚ) ^ 3 * B) := by
    refine hlog.trans ?_
    convert (hfirst.sub hsecond).add hthird using 1 <;> simp only [B, pow_one] <;> ring
  have hBI : B ∈ R := bernoulli_integral (by omega)
  have hcoef : -2 / 3 * B ∈ R := R.mul_mem
    (R.mul_mem (R.neg_mem (integralRat_nat 2)) h3i) hBI
  have hz : Cong p 2 (-2 / 3 * (p : ℚ) ^ 3 * B) 0 := by
    convert (((Cong.of_integral hcoef).mul_prime_pow 3).descend (by omega : 2 ≤ 3)) using 1 <;> ring
  have hx₂ : Cong p 2 x 0 := (log_three_linear h5 hx).symm.trans ((hmain.descend (by omega)).trans hz)
  have hmod : Cong p 4 x (-2 / 3 * (p : ℚ) ^ 3 * B) :=
    (log_three_linear h5 hx₂).symm.trans hmain
  have hC : (central p : ℚ) = 2 * C := by
    dsimp only [central, C]
    exact_mod_cast (Nat.choose_mul_right (m := 2) (n := p) (by omega))
  rw [hC]
  convert (hmod.add (Cong.refl (1 : ℚ))).mul_left (integralRat_nat 2) using 1 <;>
    (try dsimp only [x, B]) <;> ring

private lemma central_reduced {p m j : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1) (hm : 2 < p)
    (hj : j ≤ m) : Cong p 1 ((central j : ℚ) / 4 ^ j) ((-1 : ℚ) ^ j * m.choose j) := by
  have hu : (2 : ℚ)⁻¹ ∈ integralRat p := integralRat_inv_of_lt (a := 2) (by omega) hm
  have hpq : (p : ℚ) = 2 * (m : ℚ) + 1 := by exact_mod_cast hp
  have hhalf : Cong p 1 (1 / 2) (-(m : ℚ)) := by
    have h := ((Cong.prime_zero (p := p)).mul_div hu).sub (Cong.refl (m : ℚ))
    convert h using 1 <;> (try rw [hpq]) <;> ring
  have h := rise_cong hhalf ((integralRat p).neg_mem (integralRat_nat m)) j
  have huj : (j.factorial : ℚ)⁻¹ ∈ integralRat p :=
    integralRat_inv_of_val_one (val_eq_one_of_nat (a := j.factorial)
      (fun hn ↦ (show ¬p ≤ j by omega) ((Fact.out : Nat.Prime p).dvd_factorial.mp hn)))
  have hc := h.mul_div huj
  have hj0 : (j.factorial : ℚ) ≠ 0 := by positivity
  rw [rise_half_exact, rise_neg_nat m j hj, mul_div_cancel_right₀ _ hj0, mul_div_cancel_right₀ _ hj0] at hc
  exact hc

private lemma normalized_central_integral {p : ℕ} [Fact p.Prime] (h : 2 < p) (j : ℕ) :
    (central j : ℚ) / 16 ^ j ∈ integralRat p := by
  let R := integralRat p
  have h₂ : (2 : ℚ)⁻¹ ∈ R := integralRat_inv_of_lt (a := 2) (by omega) h
  have h₁₆ : (16 : ℚ)⁻¹ ∈ R := by
    convert (R.pow_mem h₂ 4) using 1 <;> norm_num
  rw [div_eq_mul_inv, ← inv_pow]
  exact R.mul_mem (integralRat_nat _) (R.pow_mem h₁₆ _)

private lemma normalized_central {p m j : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1)
    (h2 : 2 < p) (hj : j ≤ m) :
    Cong p 1 ((central j : ℚ) / 16 ^ j) ((-1 : ℚ) ^ m * central (m - j)) := by
  let R := integralRat p
  let r := m - j
  have hr : r ≤ m := by dsimp [r]; omega
  have hm : j + r = m := by dsimp [r]; omega
  have hjr : m.choose r = m.choose j := Nat.choose_symm hj
  have hnu : Cong p 1 ((4 : ℚ) ^ m) 1 := by
    have h := fermat_rat (p := p) (a := 2) (by omega) h2
    rw [show p - 1 = 2 * m by omega, pow_mul] at h
    exact h
  have hone : (-1 : ℚ) ∈ R := R.neg_mem R.one_mem
  have hsign : (-1 : ℚ) ^ m * ((-1 : ℚ) ^ r * m.choose r) =
      (-1 : ℚ) ^ j * m.choose j := by
    rw [hjr]
    conv_lhs => rw [← hm, pow_add]
    have hh : (-1 : ℚ) ^ r * (-1 : ℚ) ^ r = 1 := by rw [← mul_pow]; norm_num
    calc
      _ = (-1 : ℚ) ^ j * (((-1 : ℚ) ^ r * (-1 : ℚ) ^ r) * (j + r).choose j) := by ring
      _ = _ := by rw [hh, one_mul, hm]
  have hleft := central_reduced hp h2 hj
  have hright := (central_reduced hp h2 hr).mul_left (R.pow_mem hone m)
  rw [hsign] at hright
  have hfour : (4 : ℚ) ∈ R := integralRat_nat 4
  have ht := (hleft.trans hright.symm).mul_right (R.pow_mem hfour r)
  have hei : (4 : ℚ) ^ r ≠ 0 := by positivity
  rw [← mul_div_assoc, div_mul_cancel₀ _ hei] at ht
  have hs := (hnu.mul_left (normalized_central_integral h2 j)).symm
  rw [mul_one] at hs
  have he : ((central j : ℚ) / 16 ^ j) * (4 : ℚ) ^ m =
      (central j : ℚ) / 4 ^ j * (4 : ℚ) ^ r := by
    rw [← hm, pow_add, show (16 : ℚ) ^ j = (4 : ℚ) ^ j * (4 : ℚ) ^ j by rw [← mul_pow]; norm_num]
    field_simp
  rw [he] at hs
  exact hs.trans ht

private lemma endpoint_factorization {p m j : ℕ} (hp : p = 2 * m + 1) (hm : j < m) :
    endpoint m j / (p : ℚ) ^ 2 =
      ((central j : ℚ) / 16 ^ j) * ((central m : ℚ) / 16 ^ m) *
        rise (1 + (p : ℚ) / 2) (m - 1 - j) ^ 2 /
        ((2 * (j : ℚ) + 1) ^ 2 * ((2 * (m - 1 - j) + 1).factorial : ℚ)) := by
  have hpq : (p : ℚ) = 2 * (m : ℚ) + 1 := by exact_mod_cast hp
  unfold endpoint
  rw [show 2 * m - j = (m + 1) + (m - 1 - j) by omega, rise_add, rise_succ, rise_half_exact,
    show 2 * m - 1 - 2 * j = 2 * (m - 1 - j) + 1 by omega, ← central_factorial,
    show (1 / 2 : ℚ) + ((m + 1 : ℕ) : ℚ) = 1 + (p : ℚ) / 2 by rw [hpq]; push_cast; ring,
    show (1 / 2 : ℚ) + (m : ℚ) = (p : ℚ) / 2 by rw [hpq]; ring,
    show (16 : ℚ) ^ m = (4 : ℚ) ^ m * (4 : ℚ) ^ m by rw [← mul_pow]; norm_num]
  have hp0 : (p : ℚ) ≠ 0 := by rw [hpq]; positivity
  have hc : (central m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero m)
  have hjo : 2 * (j : ℚ) + 1 ≠ 0 := by positivity
  field_simp [Nat.factorial_ne_zero, hp0, hc, hjo]
  <;> ring

private lemma normalize_endpoint {p m j : ℕ} [Fact p.Prime]
    (hp : p = 2 * m + 1) (hm : j < m) :
    Cong p 1 (endpoint m j / (p : ℚ) ^ 2) (-4 / (2 * (j : ℚ) + 1) ^ 3) := by
  let R := integralRat p
  let r := m - 1 - j
  let J : ℚ := 2 * (j : ℚ) + 1
  let A : ℚ := ((2 * r + 1).factorial : ℚ)
  have hr : r + 1 = m - j := by dsimp [r]; omega
  have hp2 : 2 < p := by omega
  have hB := normalized_central hp hp2 (show j ≤ m by omega)
  have hmB : Cong p 1 ((central m : ℚ) / 16 ^ m) ((-1 : ℚ) ^ m) := by
    simpa only [Nat.sub_self, central, Nat.choose_zero_right, Nat.cast_one, mul_one] using
      (normalized_central hp hp2 (j := m) le_rfl)
  have hsI : (-1 : ℚ) ^ m ∈ R := R.pow_mem (R.neg_mem R.one_mem) _
  have hs : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by rw [← mul_pow]; norm_num
  have hbprod : Cong p 1 (((central j : ℚ) / 16 ^ j) * ((central m : ℚ) / 16 ^ m))
      (central (r + 1) : ℚ) := by
    have h := hB.mul hmB (R.mul_mem hsI (integralRat_nat _)) (normalized_central_integral hp2 m)
    rw [← hr] at h
    convert h using 1
    rw [mul_right_comm, hs, one_mul]
  have hinv2 : (2 : ℚ)⁻¹ ∈ R := integralRat_inv_of_lt (a := 2) (by omega) hp2
  have hplus : Cong p 1 (1 + (p : ℚ) / 2) 1 := by
    simpa only [zero_div, add_zero] using (Cong.refl (1 : ℚ)).add
      ((Cong.prime_zero (p := p)).mul_div hinv2)
  have hRise : Cong p 1 (rise (1 + (p : ℚ) / 2) r) (r.factorial : ℚ) := by
    simpa only [rise_one] using rise_cong hplus R.one_mem r
  have hRI := hRise.integral_left (integralRat_nat r.factorial)
  have hJpos : 0 < J := by dsimp [J]; positivity
  have hJinv : J⁻¹ ∈ R := by
    have h := integralRat_inv_of_lt (p := p) (a := 2 * j + 1) (by omega) (by omega)
    simpa only [J, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using h
  have hAinv : A⁻¹ ∈ R := by
    apply integralRat_inv_of_val_one (val_eq_one_of_nat (a := (2 * r + 1).factorial) ?_)
    rw [(Fact.out : Nat.Prime p).dvd_factorial]
    omega
  have hden : (J ^ 2 * A)⁻¹ ∈ R := by
    have ha0 : A ≠ 0 := by dsimp [A]; positivity
    rw [show (J ^ 2 * A)⁻¹ = A⁻¹ * (J⁻¹) ^ 2 by field_simp [hJpos.ne', ha0] <;> ring]
    exact R.mul_mem hAinv (R.pow_mem hJinv 2)
  have hnum := (hbprod.mul (hRise.pow (integralRat_nat _) 2) (integralRat_nat _)
    (R.pow_mem hRI 2)).mul_div hden
  rw [endpoint_factorization hp hm]
  change Cong p 1 (((central j : ℚ) / 16 ^ j) * ((central m : ℚ) / 16 ^ m) *
      rise (1 + (p : ℚ) / 2) r ^ 2 / (J ^ 2 * A)) (-4 / J ^ 3)
  refine hnum.trans ?_
  have hc := central_factorial (r + 1)
  rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Nat.factorial_succ r,
    Nat.factorial_succ (2 * r + 1)] at hc
  push_cast at hc
  have hr0 : (r : ℚ) + 1 ≠ 0 := by positivity
  have hA0 : A ≠ 0 := by dsimp [A]; positivity
  have hpq : ((2 * (r + 1) : ℕ) : ℚ) + J = p := by
    dsimp [J]
    exact_mod_cast (show 2 * (r + 1) + (2 * j + 1) = p by omega)
  have hc' : (central (r + 1) : ℚ) * (r.factorial : ℚ) ^ 2 = 2 * A / ((r : ℚ) + 1) := by
    apply (eq_div_iff hr0).mpr
    apply (mul_left_inj' hr0).mp
    dsimp only [A]
    convert hc using 1 <;> ring
  rw [hc']
  have hba : Cong p 1 ((2 * (r + 1) : ℕ) : ℚ) (-J) := by
    rw [show ((2 * (r + 1) : ℕ) : ℚ) = (p : ℚ) - J by linarith only [hpq], ← zero_sub J]
    exact Cong.prime_zero.sub (Cong.refl J)
  have hb0 : ((2 * (r + 1) : ℕ) : ℚ) ≠ 0 := by positivity
  have hbi := integralRat_inv_of_lt (p := p) (a := 2 * (r + 1)) (by omega) (by omega)
  have hba' := hba.inv hb0 (neg_ne_zero.mpr hJpos.ne')
    hbi (by simpa only [inv_neg] using R.neg_mem hJinv)
  have h4I : 4 / J ^ 2 ∈ R := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact R.mul_mem (integralRat_nat 4) (R.pow_mem hJinv 2)
  convert hba'.mul_left h4I using 1
  · push_cast
    field_simp [hJpos.ne', hA0, hr0]
    <;> ring
  · field_simp [hJpos.ne']
    <;> ring

private lemma first_congruence {p m : ℕ} [Fact p.Prime]
    (hp : p = 2 * m + 1) (h5 : 5 ≤ p) :
    Cong p 3 (firstSum p) (-(p : ℚ) ^ 2 * bernoulli (p - 3)) := by
  let R := integralRat p
  let f (j : ℕ) : ℚ := -4 / (2 * (j : ℚ) + 1) ^ 3
  have hFirst := first_sum_endpoint m
  rw [← hp] at hFirst
  rw [hFirst]
  have hs : Cong p 3 (∑ j ∈ range m, endpoint m j)
      (∑ j ∈ range m, (p : ℚ) ^ 2 * f j) := by
    refine Cong.sum fun j hj ↦ ?_
    have h := (normalize_endpoint hp (mem_range.mp hj)).mul_prime_pow 2
    have hp0 := prime_cast_ne_zero (p := p)
    have hx : (p : ℚ) ^ 2 * (endpoint m j / (p : ℚ) ^ 2) = endpoint m j := by
      field_simp
    rw [hx] at h
    exact h
  rw [← mul_sum] at hs
  have hf : Cong p 1 (∑ j ∈ range m, f j) ((1 / 2) * harmonic 3 m) := by
    rw [← sum_range_reflect f m, harmonic, mul_sum]
    refine Cong.sum fun k hk ↦ ?_
    have hkm := mem_range.mp hk
    have h := reflect_inverse_cube (p := p) (a := 2 * (k + 1)) (by omega) (by omega)
    have hc : (2 * (m - 1 - k) + 1 : ℕ) = p - 2 * (k + 1) := by omega
    have hc' : (2 : ℚ) * ((m - 1 - k : ℕ) : ℚ) + 1 = ((p - 2 * (k + 1) : ℕ) : ℚ) := by
      exact_mod_cast hc
    have him : (-4 : ℚ) ∈ R := R.neg_mem (integralRat_nat 4)
    convert h.mul_left him using 1
    · simp only [f, hc']
      ring
    · push_cast
      have hkp : (k : ℚ) + 1 ≠ 0 := by positivity
      field_simp
      <;> ring
  have h2i : (1 / 2 : ℚ) ∈ R := by
    rw [one_div]
    exact integralRat_inv_of_lt (a := 2) (by omega) (by omega)
  have hf' : Cong p 1 (∑ j ∈ range m, f j) (-bernoulli (p - 3)) :=
    hf.trans (by
      convert (reciprocal_cubes_half hp h5).mul_left h2i using 1 <;> ring)
  convert (hs.trans (hf'.mul_prime_pow 2)) using 1 <;> ring

-- The exact factorial and Legendre identities used in Mao (2.11) and (2.12).
private lemma strehl (n : ℕ) :
    franel n = ∑ k ∈ range (n + 1), n.choose k * central k * k.choose (n - k) := by
  classical
  have hv (a b c : ℕ) : (a + b).choose c = ∑ j ∈ range (c + 1), a.choose j * b.choose (c - j) := by
    rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hinner (j : ℕ) (hj : j ≤ n) :
      (∑ k ∈ range (n + 1), (n.choose k) ^ 2 * (k.choose j * k.choose (n - j))) =
        (n.choose j) ^ 3 := by
    have hcut :
        (∑ k ∈ Icc j n, (n.choose k) ^ 2 * (k.choose j * k.choose (n - j))) =
          ∑ k ∈ range (n + 1), (n.choose k) ^ 2 * (k.choose j * k.choose (n - j)) := by
      refine sum_subset (fun k hk ↦ mem_range.mpr (by have := (mem_Icc.mp hk).2; omega)) ?_
      intro k hk hnot
      have hkn := mem_range.mp hk
      have hkj : k < j := by
        by_contra! h
        exact hnot (mem_Icc.mpr ⟨h, by omega⟩)
      simp [Nat.choose_eq_zero_of_lt hkj]
    have hprod (k : ℕ) (hk : k ∈ Icc j n) :
        (n.choose k) ^ 2 * (k.choose j * k.choose (n - j)) =
          (n.choose j) ^ 2 * ((n - j).choose (k - j) * j.choose (n - k)) := by
      have hjk := (mem_Icc.mp hk).1
      have hkn := (mem_Icc.mp hk).2
      by_cases hm : n - j ≤ k
      · have hsum : (k - (n - j)) + (n - k) = j := by omega
        calc
          _ = (n.choose k * k.choose j) * (n.choose k * k.choose (n - j)) := by ring
          _ = (n.choose j * (n - j).choose (k - j)) *
                (n.choose (n - j) * (n - (n - j)).choose (k - (n - j))) := by
            rw [Nat.choose_mul hjk, Nat.choose_mul hm]
          _ = _ := by
            rw [Nat.choose_symm hj, Nat.sub_sub_self hj,
              Nat.choose_symm_of_eq_add hsum.symm]
            ring
      · simp [Nat.choose_eq_zero_of_lt (show k < n - j by omega),
          Nat.choose_eq_zero_of_lt (show j < n - k by omega)]
    have hcc : Icc j n = Ico j (n + 1) := by
      ext k
      simp only [mem_Icc, mem_Ico]
      omega
    have hvs : (∑ k ∈ Icc j n, (n - j).choose (k - j) * j.choose (n - k)) = n.choose j := by
      rw [hcc, sum_Ico_eq_sum_range, show n + 1 - j = n - j + 1 by omega]
      have h := hv (n - j) j (n - j)
      rw [Nat.sub_add_cancel hj, Nat.choose_symm hj] at h
      rw [h]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [Nat.add_sub_cancel_left, show n - (j + k) = n - j - k by omega]
    rw [← hcut, sum_congr rfl hprod, ← mul_sum, hvs]
    ring
  calc
    franel n = ∑ j ∈ range (n + 1),
        ∑ k ∈ range (n + 1), (n.choose k) ^ 2 * (k.choose j * k.choose (n - j)) := by
      unfold franel
      exact sum_congr rfl (fun j hj ↦ (hinner j (Nat.le_of_lt_succ (mem_range.mp hj))).symm)
    _ = ∑ k ∈ range (n + 1), (n.choose k) ^ 2 * (2 * k).choose n := by
      rw [sum_comm]
      simp only [← mul_sum, two_mul, ← hv]
    _ = _ := by
      refine sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [pow_two, mul_assoc, mul_comm (n.choose k) ((2 * k).choose n), Nat.choose_mul hkn,
        show 2 * k - k = k by omega, central, mul_assoc]

private def dombTerm (n j : ℕ) : ℚ :=
  (n.choose j : ℚ) ^ 2 * central j * central (n - j)

private lemma dombTerm_zero {n j : ℕ} (h : n < j) : dombTerm n j = 0 := by
  simp [dombTerm, Nat.choose_eq_zero_of_lt h]

private lemma two_sub_one_ne (n j : ℕ) : 2 * ((n : ℚ) - j) - 1 ≠ 0 := by
  have h := half_sub_ne_zero n j
  intro hz
  apply h
  linarith only [hz]

private lemma domb_term_top (n j : ℕ) :
    dombTerm n j =
      (((n : ℚ) + 1 - j) ^ 3 / (2 * ((n : ℚ) + 1) ^ 2 * (2 * ((n : ℚ) + 1 - j) - 1))) *
        dombTerm (n + 1) j := by
  by_cases h : j ≤ n
  · unfold dombTerm
    rw [choose_cast_top n j, show n + 1 - j = (n - j) + 1 by omega, central_cast_succ]
    push_cast [Nat.cast_sub h]
    have hn : (n : ℚ) + 1 ≠ 0 := by positivity
    have hj : (n : ℚ) - j + 1 ≠ 0 := by
      have hh : (j : ℚ) ≤ n := by exact_mod_cast h
      linarith
    have hNj : 2 * ((n : ℚ) + 1 - j) - 1 ≠ 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using two_sub_one_ne (n + 1) j
    rw [show (n : ℚ) - j + 1 = (n : ℚ) + 1 - j by ring,
      show 2 * ((n : ℚ) - j) + 1 = 2 * ((n : ℚ) + 1 - j) - 1 by ring]
    set A := (n : ℚ) + 1 - j
    set B := 2 * A - 1
    have hA : A ≠ 0 := by
      dsimp only [A]
      have hh := hj
      convert hh using 1 <;> ring
    field_simp [hn, hA, hNj] <;> (dsimp only [B]; ring)
  · by_cases h' : j = n + 1
    · rw [dombTerm_zero (by omega : n < j), h']
      simp
    · rw [dombTerm_zero (by omega : n < j), dombTerm_zero (by omega : n + 1 < j), mul_zero]

private lemma domb_term_right (n j : ℕ) :
    dombTerm n (j + 1) =
      ((n : ℚ) - j) ^ 3 * (2 * (j : ℚ) + 1) /
        (((j : ℚ) + 1) ^ 3 * (2 * ((n : ℚ) - j) - 1)) * dombTerm n j := by
  by_cases h : j < n
  · unfold dombTerm
    rw [choose_cast_right, central_cast_succ j, show n - j = (n - (j + 1)) + 1 by omega,
      central_cast_succ (n - (j + 1))]
    push_cast [Nat.cast_sub (show j + 1 ≤ n by omega)]
    have hj : (j : ℚ) + 1 ≠ 0 := by positivity
    have hn : (n : ℚ) - ((j : ℚ) + 1) + 1 ≠ 0 := by
      have hh : (j : ℚ) + 1 ≤ n := by exact_mod_cast (show j + 1 ≤ n by omega)
      linarith
    have hNj := two_sub_one_ne n j
    rw [show (n : ℚ) - ((j : ℚ) + 1) + 1 = (n : ℚ) - j by ring,
      show 2 * ((n : ℚ) - ((j : ℚ) + 1)) + 1 = 2 * ((n : ℚ) - j) - 1 by ring]
    set A := (n : ℚ) - j
    set B := 2 * A - 1
    have hA : A ≠ 0 := by
      dsimp only [A]
      convert hn using 1 <;> ring
    field_simp [hj, hA, hNj] <;> (dsimp only [B]; ring)
  · by_cases h' : j = n
    · rw [dombTerm_zero (by omega : n < j + 1), h']
      simp
    · rw [dombTerm_zero (by omega : n < j + 1), dombTerm_zero (by omega : n < j), mul_zero]

private def dombRecWeight (N : ℚ) : ℚ := 2 * (2 * N - 1) * (5 * N * (N - 1) + 2)

private def dombCertificate (N x : ℚ) : ℚ :=
  x ^ 3 * (-12 * N ^ 3 + 26 * N ^ 2 * x + 10 * N ^ 2 - 18 * N * x ^ 2 -
    15 * N * x + 4 * x ^ 3 + 6 * x ^ 2) / (N ^ 2 * (2 * (N - x) - 1))

private lemma domb_recurrence (n : ℕ) :
    ((n : ℚ) + 2) ^ 3 * domb (n + 2) =
      dombRecWeight ((n : ℚ) + 2) * domb (n + 1) - 64 * ((n : ℚ) + 1) ^ 3 * domb n := by
  let G (n j : ℕ) : ℚ := dombCertificate ((n : ℚ) + 2) j * dombTerm (n + 2) j
  have hs (n j : ℕ) (_ : j < n + 3) :
      ((n : ℚ) + 2) ^ 3 * dombTerm (n + 2) j -
        dombRecWeight ((n : ℚ) + 2) * dombTerm (n + 1) j -
          (-(64 * ((n : ℚ) + 1) ^ 3)) * dombTerm n j = G n (j + 1) - G n j := by
    dsimp only [G, dombCertificate, dombRecWeight]
    rw [domb_term_right (n + 2) j, domb_term_top n j, domb_term_top (n + 1) j]
    push_cast
    have h₁ : 2 * ((n : ℚ) + 1 - j) - 1 ≠ 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using two_sub_one_ne (n + 1) j
    have h₂ : 2 * ((n : ℚ) + 2 - j) - 1 ≠ 0 := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using two_sub_one_ne (n + 2) j
    rw [show (n : ℚ) + 1 + 1 = (n : ℚ) + 2 by ring,
      show 2 * ((n : ℚ) + 2 - ((j : ℚ) + 1)) - 1 = 2 * ((n : ℚ) + 1 - j) - 1 by ring]
    set A := 2 * ((n : ℚ) + 2 - j) - 1
    set B := 2 * ((n : ℚ) + 1 - j) - 1
    have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have hn2 : (n : ℚ) + 2 ≠ 0 := by positivity
    have hj : (j : ℚ) + 1 ≠ 0 := by positivity
    field_simp [h₁, h₂, hn1, hn2, hj]
    dsimp only [A, B]
    ring
  have he (n : ℕ) : G n (n + 3) = G n 0 := by
    simp [G, dombCertificate, dombTerm_zero (by omega : n + 2 < n + 3)]
  have h := sum_recurrence dombTerm G (fun _ _ h ↦ dombTerm_zero h)
    (fun n ↦ ((n : ℚ) + 2) ^ 3) (fun n ↦ dombRecWeight ((n : ℚ) + 2))
    (fun n ↦ -(64 * ((n : ℚ) + 1) ^ 3)) hs he n
  unfold domb
  push_cast
  simpa only [dombTerm, neg_mul, ← sub_eq_add_neg] using h

private def legendreWeight (n j : ℕ) : ℚ := (n.choose j : ℚ) * (n + j).choose j

private lemma legendre_zero {n j : ℕ} (h : n < j) : legendreWeight n j = 0 := by
  simp [legendreWeight, Nat.choose_eq_zero_of_lt h]

private lemma legendre_top (n j : ℕ) :
    legendreWeight n j = legendreWeight (n + 1) j *
      ((n : ℚ) + 1 - j) / ((n : ℚ) + 1 + j) := by
  unfold legendreWeight
  rw [choose_cast_top n j, choose_cast_top (n + j) j, show n + j + 1 = n + 1 + j by omega]
  push_cast
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  have hj : (n : ℚ) + j + 1 ≠ 0 := by positivity
  have hj' : (n : ℚ) + 1 + j ≠ 0 := by positivity
  field_simp [hn, hj, hj']
  <;> ring

private lemma legendre_left (n j : ℕ) (hj : j < n) :
    legendreWeight n j = legendreWeight n (j + 1) *
      ((j : ℚ) + 1) ^ 2 / (((n : ℚ) - j) * ((n : ℚ) + j + 1)) := by
  have h := congrArg (fun k : ℕ ↦ (k : ℚ)) (Nat.add_one_mul_choose_eq (n + j) j)
  rw [show n + j + 1 = n + (j + 1) by omega] at h
  push_cast at h
  have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
  have h' : ((n + (j + 1)).choose (j + 1) : ℚ) =
      ((n : ℚ) + j + 1) * (n + j).choose j / ((j : ℚ) + 1) := by
    apply (eq_div_iff hj1).mpr
    linear_combination -h
  unfold legendreWeight
  rw [h', choose_cast_right]
  have hn : (n : ℚ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Nat.ne_of_gt hj))
  have hp : (n : ℚ) + j + 1 ≠ 0 := by positivity
  field_simp [hj1, hn, hp]

private def signedFranel (j : ℕ) : ℚ := (-1 : ℚ) ^ j * (franel j : ℚ) / 8 ^ j

private lemma signed_franel_recurrence (j : ℕ) :
    8 * ((j : ℚ) + 2) ^ 2 * signedFranel (j + 2) +
      recWeight ((j : ℚ) + 2) * signedFranel (j + 1) -
      ((j : ℚ) + 1) ^ 2 * signedFranel j = 0 := by
  calc
    _ = (-1 : ℚ) ^ j / ((8 : ℚ) ^ j * 8) *
        (((j : ℚ) + 2) ^ 2 * (franel (j + 2) : ℚ) -
          recWeight ((j : ℚ) + 2) * franel (j + 1) -
          8 * ((j : ℚ) + 1) ^ 2 * franel j) := by
      simp only [signedFranel, pow_succ (8 : ℚ) (j + 1), pow_succ (8 : ℚ) j,
        pow_succ (-1 : ℚ) (j + 1), pow_succ (-1 : ℚ) j]
      field_simp
      <;> ring
    _ = 0 := by rw [franel_recurrence]; ring

private def adjointWeight (n j : ℕ) : ℚ :=
  (2 * (n : ℚ) - 1) * ((n : ℚ) - j) * ((n : ℚ) - j - 1) *
    legendreWeight n j / ((j : ℚ) + 1) ^ 2

private def adjointA (n : ℕ) : ℕ → ℚ
  | 0 => 0
  | 1 => 8 * (2 * (n : ℚ) - 1)
  | j + 2 => 8 * ((j : ℚ) + 2) ^ 2 * adjointWeight n j

private def adjointB (n : ℕ) : ℕ → ℚ
  | 0 => 2 * (2 * (n : ℚ) - 1)
  | j + 1 => recWeight ((j : ℚ) + 2) * adjointWeight n j

private lemma adjoint_coefficient (n j : ℕ) (hj : j ≤ n + 2) :
    adjointA (n + 2) j + adjointB (n + 2) j - ((j : ℚ) + 1) ^ 2 * adjointWeight (n + 2) j =
      4 * ((n : ℚ) + 2) ^ 3 * legendreWeight (n + 2) j -
        (dombRecWeight ((n : ℚ) + 2) / 2) * legendreWeight (n + 1) j +
        4 * ((n : ℚ) + 1) ^ 3 * legendreWeight n j := by
  rcases j with _ | _ | j
  · norm_num [adjointA, adjointB, adjointWeight, legendreWeight, recWeight, dombRecWeight]
    <;> ring
  · norm_num [adjointA, adjointB, adjointWeight, legendreWeight, recWeight, dombRecWeight]
    <;> ring
  · dsimp only [adjointA, adjointB, adjointWeight, recWeight, dombRecWeight]
    rw [legendre_left (n + 2) j (by omega), legendre_left (n + 2) (j + 1) (by omega),
      legendre_top n (j + 2), legendre_top (n + 1) (j + 2)]
    push_cast
    have hjn : (j : ℚ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
    have h₁ : (n : ℚ) + 2 - j ≠ 0 := by linarith
    have h₂ : (n : ℚ) + 2 - ((j : ℚ) + 1) ≠ 0 := by linarith
    have h₃ : (n : ℚ) + 2 + j + 1 ≠ 0 := by positivity
    have h₄ : (n : ℚ) + 2 + ((j : ℚ) + 1) + 1 ≠ 0 := by positivity
    have h₅ : (n : ℚ) + 1 + ((j : ℚ) + 2) ≠ 0 := by positivity
    have h₆ : (n : ℚ) + 1 + 1 + ((j : ℚ) + 2) ≠ 0 := by positivity
    have h₇ : (j : ℚ) + 1 ≠ 0 := by positivity
    have h₈ : (j : ℚ) + 1 + 1 ≠ 0 := by positivity
    have h₉ : (j : ℚ) + 2 + 1 ≠ 0 := by positivity
    field_simp [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]
    <;> ring

private def legendreSum (n : ℕ) : ℚ :=
  ∑ j ∈ range (n + 1), legendreWeight n j * signedFranel j

private lemma adjoint_sum (n : ℕ) :
    ∑ j ∈ range (n + 3),
      (adjointA (n + 2) j + adjointB (n + 2) j -
        ((j : ℚ) + 1) ^ 2 * adjointWeight (n + 2) j) * signedFranel j = 0 := by
  let W := adjointWeight (n + 2)
  have hA :
      (∑ j ∈ range (n + 3), adjointA (n + 2) j * signedFranel j) =
        (∑ j ∈ range (n + 1), 8 * ((j : ℚ) + 2) ^ 2 * W j * signedFranel (j + 2)) +
          (8 * (2 * ((n + 2 : ℕ) : ℚ) - 1)) * signedFranel 1 := by
    rw [sum_range_succ', sum_range_succ']
    simp only [adjointA, zero_mul, add_zero, W]
  have hB :
      (∑ j ∈ range (n + 3), adjointB (n + 2) j * signedFranel j) =
        (∑ j ∈ range (n + 2), recWeight ((j : ℚ) + 2) * W j * signedFranel (j + 1)) +
          (2 * (2 * ((n + 2 : ℕ) : ℚ) - 1)) * signedFranel 0 := by
    rw [sum_range_succ']
    rfl
  have hw1 : W (n + 1) = 0 := by
    dsimp only [W, adjointWeight]
    push_cast
    rw [show (n : ℚ) + 2 - ((n : ℚ) + 1) - 1 = 0 by ring]
    simp
  have hw2 : W (n + 2) = 0 := by simp [W, adjointWeight]
  have hB' :
      (∑ j ∈ range (n + 2), recWeight ((j : ℚ) + 2) * W j * signedFranel (j + 1)) =
      ∑ j ∈ range (n + 1), recWeight ((j : ℚ) + 2) * W j * signedFranel (j + 1) := by
    rw [sum_range_succ, hw1, mul_zero, zero_mul, add_zero]
  have hC :
      (∑ j ∈ range (n + 3), ((j : ℚ) + 1) ^ 2 * W j * signedFranel j) =
      ∑ j ∈ range (n + 1), ((j : ℚ) + 1) ^ 2 * W j * signedFranel j := by
    rw [sum_range_succ, sum_range_succ, hw1, hw2, mul_zero, zero_mul, mul_zero, zero_mul, add_zero, add_zero]
  have hz :
      (∑ j ∈ range (n + 1), (8 * ((j : ℚ) + 2) ^ 2 * W j * signedFranel (j + 2) +
          recWeight ((j : ℚ) + 2) * W j * signedFranel (j + 1) -
          ((j : ℚ) + 1) ^ 2 * W j * signedFranel j)) = 0 := by
    refine sum_eq_zero fun j _ ↦ ?_
    have h := signed_franel_recurrence j
    linear_combination W j * h
  rw [sum_sub_distrib, sum_add_distrib] at hz
  simp only [add_mul, sub_mul, sum_sub_distrib, sum_add_distrib]
  rw [hA, hB, hB', hC]
  have hbase : (8 * (2 * ((n + 2 : ℕ) : ℚ) - 1)) * signedFranel 1 +
      (2 * (2 * ((n + 2 : ℕ) : ℚ) - 1)) * signedFranel 0 = 0 := by
    norm_num [signedFranel, franel, sum_range_succ]
    <;> ring
  linarith only [hz, hbase]

private lemma legendre_recurrence (n : ℕ) :
    4 * ((n : ℚ) + 2) ^ 3 * legendreSum (n + 2) =
      (dombRecWeight ((n : ℚ) + 2) / 2) * legendreSum (n + 1) -
        4 * ((n : ℚ) + 1) ^ 3 * legendreSum n := by
  have hs := adjoint_sum n
  have hp := sum_congr (s₁ := range (n + 3)) rfl (fun j hj ↦
    congrArg (fun a : ℚ ↦ a * signedFranel j) (adjoint_coefficient n j (by
      have := mem_range.mp hj
      omega)))
  rw [hp] at hs
  simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum] at hs
  have h1 : (∑ j ∈ range (n + 3), legendreWeight (n + 1) j * signedFranel j) = legendreSum (n + 1) := by
    rw [sum_range_succ, legendre_zero (show n + 1 < n + 2 by omega), zero_mul, add_zero]
    rfl
  have h0 : (∑ j ∈ range (n + 3), legendreWeight n j * signedFranel j) = legendreSum n := by
    rw [sum_range_succ, sum_range_succ, legendre_zero (show n < n + 1 by omega),
      legendre_zero (show n < n + 2 by omega), zero_mul, zero_mul, add_zero, add_zero]
    rfl
  rw [h1, h0] at hs
  change 4 * (((n : ℚ) + 2) ^ 3 * legendreSum (n + 2)) -
      dombRecWeight ((n : ℚ) + 2) / 2 * legendreSum (n + 1) +
      4 * (((n : ℚ) + 1) ^ 3 * legendreSum n) = 0 at hs
  linarith only [hs]

private lemma normalized_domb_transform (n : ℕ) :
    (domb n : ℚ) / 8 ^ n = legendreSum n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · norm_num [domb, central, legendreSum, legendreWeight, signedFranel, franel]
    · norm_num [domb, central, legendreSum, legendreWeight, signedFranel, franel, sum_range_succ]
    · have hl := legendre_recurrence n
      have hD := domb_recurrence n
      rw [← ih (n + 1) (by omega), ← ih n (by omega)] at hl
      apply (mul_right_inj' (show (4 : ℚ) * ((n : ℚ) + 2) ^ 3 ≠ 0 by positivity)).mp
      rw [hl, pow_succ (8 : ℚ) (n + 1), pow_succ (8 : ℚ) n]
      have hscale :
          4 * ((n : ℚ) + 2) ^ 3 * ((domb (n + 2) : ℚ) / (8 ^ n * 8 * 8)) =
            (((n : ℚ) + 2) ^ 3 * (domb (n + 2) : ℚ)) / (16 * 8 ^ n) := by
        field_simp
        <;> ring
      rw [hscale, hD]
      field_simp
      <;> ring

private lemma domb_transform (n : ℕ) :
    (domb n : ℚ) = ∑ k ∈ range (n + 1),
      (n.choose k : ℚ) * (n + k).choose k * 8 ^ (n - k) * (-1) ^ k * franel k := by
  have h := (div_eq_iff (by positivity : (8 : ℚ) ^ n ≠ 0)).mp (normalized_domb_transform n)
  rw [h, legendreSum, sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  unfold legendreWeight signedFranel
  rw [show (8 : ℚ) ^ n = (8 : ℚ) ^ (n-k) * (8 : ℚ) ^ k by rw [← pow_add, Nat.sub_add_cancel hkn]]
  field_simp
  <;> ring

private lemma choose_prime_sub_one {p k : ℕ} [Fact p.Prime] (hk : k < p) :
    Cong p 1 (((p - 1).choose k : ℕ) : ℚ) ((-1 : ℚ) ^ k) := by
  let R := integralRat p
  have h : Cong p 1 (∏ j ∈ range k, (1 + (p : ℚ) * (-1 / ((j + 1 : ℕ) : ℚ)))) 1 :=
    first_order_product (fun j hj ↦ by
      have := mem_range.mp hj
      rw [div_eq_mul_inv]
      exact R.mul_mem (R.neg_mem R.one_mem) (integralRat_inv_of_lt (by omega) (by omega)))
  simp_rw [← mul_div_assoc, mul_neg_one] at h
  have hp1 : 1 ≤ p := by omega
  rw [product_shift, show 1 + -(p : ℚ) = -((p - 1 : ℕ) : ℚ) by rw [Nat.cast_sub hp1]; push_cast; ring,
    rise_neg_nat _ k (by omega), mul_div_cancel_right₀ _ (by positivity)] at h
  have hs : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hh := h.mul_left (R.pow_mem (R.neg_mem R.one_mem) k)
  rw [← mul_assoc, hs, one_mul, mul_one] at hh
  exact hh

private lemma alternating_cubes (p m : ℕ) (hp : p = 2 * m + 1) :
    (∑ k ∈ range (p - 1), (-1 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ) ^ 3) =
      harmonic 3 (p - 1) - 1 / 4 * harmonic 3 m := by
  rw [harmonic, harmonic, show p - 1 = 2 * m by omega]
  have h :
      (∑ k ∈ range (2 * m), (-1 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ) ^ 3) =
        ∑ k ∈ range m, (-(1 / ((2 * (k + 1) : ℕ) : ℚ) ^ 3) + 1 / ((2 * k + 1 : ℕ) : ℚ) ^ 3) := by
    let f (k : ℕ) : ℚ := (-1 : ℚ) ^ (k - 1) / (k : ℚ) ^ 3
    have hu := sum_residue_pairs f m
    simp only [f, Nat.add_sub_cancel] at hu
    rw [hu]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, pow_succ (-1 : ℚ) (2*k),
      pow_mul]
    norm_num
    <;> ring
  rw [h, sum_residue_pairs (fun k ↦ 1 / (k : ℚ) ^ 3) m, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  push_cast
  have h₁ : (k : ℚ) + 1 ≠ 0 := by positivity
  have h₂ : (2 : ℚ) * k + 1 ≠ 0 := by positivity
  field_simp [h₁, h₂]
  <;> ring

private lemma franel_prime {p m : ℕ} [Fact p.Prime]
    (hp : p = 2 * m + 1) (h5 : 5 ≤ p) :
    Cong p 4 (franel p : ℚ) (2 + (p : ℚ) ^ 3 * bernoulli (p - 3) / 2) := by
  let R := integralRat p
  let B := bernoulli (p - 3)
  have hsum :
      (franel p : ℚ) = 2 + ∑ k ∈ range (p - 1), (p.choose (k + 1) : ℚ) ^ 3 := by
    unfold franel
    push_cast
    rw [sum_range_succ, show p = (p - 1) + 1 by omega, sum_range_succ']
    simp
    <;> ring
  have hmod : Cong p 4 (∑ k ∈ range (p - 1), (p.choose (k + 1) : ℚ) ^ 3)
      (∑ k ∈ range (p - 1), (p : ℚ) ^ 3 * ((-1 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ) ^ 3)) := by
    refine Cong.sum fun k hk ↦ ?_
    have hk' := mem_range.mp hk
    have hchoose := congrArg (fun i : ℕ ↦ (i : ℚ)) (Nat.add_one_mul_choose_eq (p - 1) k)
    rw [show p - 1 + 1 = p by omega] at hchoose
    push_cast at hchoose
    have hk0 : (k : ℚ) + 1 ≠ 0 := by positivity
    have hchoose' : (p.choose (k + 1) : ℚ) =
        (p : ℚ) * (((p - 1).choose k : ℚ) / ((k : ℚ) + 1)) := by
      rw [← mul_div_assoc]
      exact (eq_div_iff hk0).mpr hchoose.symm
    have hkI : (((k + 1 : ℕ) : ℚ)⁻¹) ∈ R := integralRat_inv_of_lt (by omega) (by omega)
    have hb : (-1 : ℚ) ^ k / ((k + 1 : ℕ) : ℚ) ∈ R := by
      rw [div_eq_mul_inv]
      exact R.mul_mem (R.pow_mem (R.neg_mem R.one_mem) k) hkI
    have h := (((choose_prime_sub_one (p := p) (k := k) (by omega)).mul_div hkI).pow hb 3).mul_prime_pow 3
    have he : ((-1 : ℚ) ^ k) ^ 3 = (-1 : ℚ) ^ k := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    convert h using 1
    · push_cast
      rw [hchoose', mul_pow]
    · rw [div_pow, he]
  rw [← mul_sum, alternating_cubes p m hp] at hmod
  have huneq : (1 / 4 : ℚ) ∈ R := by
    have h2i : (2 : ℚ)⁻¹ ∈ R := integralRat_inv_of_lt (a := 2) (by omega) (by omega)
    convert R.pow_mem h2i 2 using 1 <;> norm_num
  have hsmall : Cong p 1 (harmonic 3 (p - 1) - 1 / 4 * harmonic 3 m) (B / 2) := by
    convert (reciprocal_cubes_full hp h5).sub ((reciprocal_cubes_half hp h5).mul_left huneq)
      using 1 <;> (try dsimp only [B]) <;> ring
  rw [hsum]
  convert (Cong.refl (2 : ℚ)).add (hmod.trans (hsmall.mul_prime_pow 3)) using 1 <;>
    (try dsimp only [B]) <;> ring

private lemma Cong.to_zmod {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (h : Cong p 1 (a : ℚ) (b : ℚ)) : (a : ZMod p) = (b : ZMod p) := by
  change Rat.padicValuation p (((a : ℚ) - b) / (p : ℚ) ^ 1) ≤ 1 at h
  rw [pow_one, map_div₀, div_le_iff₀ (by rw [Rat.padicValuation_self]; exact WithZero.exp_pos),
    one_mul, ← Int.cast_sub, Rat.padicValuation_cast] at h
  have hlt : Rat.padicValuation p (p : ℚ) < 1 := by
    rw [Rat.padicValuation_self, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have hd := Int.padicValuation_lt_one_iff.mp (h.trans_lt hlt)
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hd

private lemma franel_recurrence_zmod (p n : ℕ) :
    (((n + 2 : ℕ) : ZMod p) ^ 2) * franel (n + 2) =
      (7 * ((n + 1 : ℕ) : ZMod p) * ((n + 2 : ℕ) : ZMod p) + 2) * franel (n + 1) +
        8 * (((n + 1 : ℕ) : ZMod p) ^ 2) * franel n := by
  have h := franel_recurrence n
  rw [recWeight, show (n : ℚ) + 2 - 1 = (n : ℚ) + 1 by ring] at h
  have hn : (n + 2) ^ 2 * franel (n + 2) =
      (7 * (n + 1) * (n + 2) + 2) * franel (n + 1) + 8 * (n + 1) ^ 2 * franel n := by exact_mod_cast h
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    congrArg (fun a : ℕ ↦ (a : ZMod p)) hn

private lemma franel_prime_sub_one_zmod {p m : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1) :
    (franel (p - 1) : ZMod p) = 1 := by
  have hi : 0 < p := (Fact.out : Nat.Prime p).pos
  unfold franel
  rw [Nat.cast_sum]
  push_cast
  calc
    _ = ∑ k ∈ range (p - 1 + 1), (-1 : ZMod p) ^ k := by
      refine sum_congr rfl fun k hk ↦ ?_
      have hk' : k < p := by have := mem_range.mp hk; omega
      have h : Cong p 1 (((p - 1).choose k : ℤ) : ℚ) (((-1 : ℤ) ^ k : ℤ) : ℚ) := by
        simpa using choose_prime_sub_one (p := p) hk'
      rw [show ((p - 1).choose k : ZMod p) = (-1 : ZMod p) ^ k by
        simpa using h.to_zmod, ← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    _ = 1 := by
      rw [show p - 1 + 1 = 2 * m + 1 by omega, sum_range_succ, pow_mul]
      suffices (∑ k ∈ range (2 * m), (-1 : ZMod p) ^ k) = 0 by simp [this]
      clear hp
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
          sum_range_succ, sum_range_succ, ih, pow_succ (-1 : ZMod p) (2*m)]
        ring

private lemma franel_reflect {p m k : ℕ} [Fact p.Prime]
    (hp : p = 2 * m + 1) (hk : k < p) :
    Cong p 1 (franel k : ℚ) ((-8 : ℚ) ^ k * franel (p - 1 - k)) := by
  let g (k : ℕ) : ZMod p := (-8 : ZMod p) ^ k * franel (p - 1 - k)
  have p0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  have h2 : 2 < p := by
    have := (Fact.out : Nat.Prime p).two_le
    omega
  have hbase := franel_prime_sub_one_zmod hp
  have gf₀ : (franel 0 : ZMod p) = g 0 := by simpa [franel, g] using hbase.symm
  have gf₁ : (franel 1 : ZMod p) = g 1 := by
    have hr := franel_recurrence_zmod p (p - 2)
    rw [show p - 2 + 2 = p by omega, show p - 2 + 1 = p - 1 by omega,
      p0, hbase, Nat.cast_sub (by omega : 1 ≤ p), p0] at hr
    simp at hr
    have hval : (2 : ZMod p) = -8 * franel (p - 2) := by linear_combination -hr
    simpa [franel, g, sum_range_succ, show p - 1 - 1 = p - 2 by omega] using hval
  have hg (j : ℕ) (hj : j + 2 < p) :
      (((j + 2 : ℕ) : ZMod p) ^ 2) * g (j + 2) =
        (7 * ((j + 1 : ℕ) : ZMod p) * ((j + 2 : ℕ) : ZMod p) + 2) * g (j + 1) +
          8 * (((j + 1 : ℕ) : ZMod p) ^ 2) * g j := by
    have hr := franel_recurrence_zmod p (p - 3 - j)
    rw [show p - 3 - j + 2 = p - (j + 1) by omega,
      show p - 3 - j + 1 = p - (j + 2) by omega,
      Nat.cast_sub (by omega : j + 1 ≤ p), Nat.cast_sub (by omega : j + 2 ≤ p), p0] at hr
    dsimp only [g]
    rw [show p - 1 - j = p - (j + 1) by omega,
      show p - 1 - (j + 1) = p - (j + 2) by omega,
      show p - 1 - (j + 2) = p - 3 - j by omega]
    rw [pow_succ (-8 : ZMod p) (j + 1), pow_succ (-8 : ZMod p) j]
    linear_combination -8 * (-8 : ZMod p) ^ j * hr
  have hmain (j : ℕ) (hj : j < p) : (franel j : ZMod p) = g j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rcases j with _ | _ | j
      · exact gf₀
      · exact gf₁
      · have hr := franel_recurrence_zmod p j
        rw [ih (j+1) (by omega) (by omega), ih j (by omega) (by omega)] at hr
        have hz : ((j + 2 : ℕ) : ZMod p) ≠ 0 := by
          rw [ne_eq, ZMod.natCast_eq_zero_iff]
          exact Nat.not_dvd_of_pos_of_lt (by omega) hj
        exact mul_left_cancel₀ (pow_ne_zero 2 hz) (hr.trans (hg j hj).symm)
  exact_mod_cast (Cong.of_zmod (p := p) (a := (franel k : ℤ))
    (b := (-8 : ℤ) ^ k * (franel (p - 1 - k) : ℤ)) (by simpa [g] using hmain k hk))

private lemma factorial_zmod_ne_zero {p n : ℕ} [Fact p.Prime] (hn : n < p) :
    (n.factorial : ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff, (Fact.out : Nat.Prime p).dvd_factorial]
  omega

private lemma factorial_reflected {p k : ℕ} [Fact p.Prime] (hk : k < p) :
    ((p - 1).factorial : ZMod p) =
      ((p - 1 - k).factorial : ZMod p) * (-1) ^ k * k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (by omega)
    have he : p - 1 - k = (p - 1 - (k + 1)) + 1 := by omega
    have hc : (((p - 1 - (k + 1)) + 1 : ℕ) : ZMod p) = -((k : ZMod p) + 1) := by
      rw [← he, show p - 1 - k = p - (k + 1) by omega, Nat.cast_sub (by omega : k + 1 ≤ p),
        ZMod.natCast_self, zero_sub, Nat.cast_add, Nat.cast_one]
    rw [he, Nat.factorial_succ, Nat.cast_mul, hc] at h
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    linear_combination h

private lemma asc_factorial_prime_zmod (p t : ℕ) :
    ((p + 1).ascFactorial t : ZMod p) = (t.factorial : ZMod p) := by
  induction t with
  | zero => simp [Nat.ascFactorial_zero]
  | succ t ih =>
    rw [Nat.ascFactorial_succ, Nat.factorial_succ]
    push_cast
    rw [ZMod.natCast_self, ih]
    ring

private lemma complementary_central {p m k : ℕ} [Fact p.Prime]
    (hp : p = 2 * m + 1) (h0 : 0 < k) (hkm : k ≤ m) :
    Cong p 2 ((central k : ℚ) * central (p - k)) (-2 * (p : ℚ) / k) := by
  have hp0 : 0 < p := by omega
  let A := (p - 1).factorial
  let t := p - 2 * k
  have hfac : (2 * (p - k)).factorial = p * (A * (p + 1).ascFactorial t) := by
    have h := (Nat.factorial_mul_ascFactorial p t).symm
    rw [show p + t = 2 * (p - k) by dsimp [t]; omega] at h
    rw [h, show p.factorial = p * A by
      dsimp only [A]
      have he : p = (p - 1) + 1 := by omega
      conv_lhs => rw [he, Nat.factorial_succ]
      rw [← he], mul_assoc]
  have hcp : central (p-k) * (p-k).factorial ^ 2 = p * (A * (p + 1).ascFactorial t) := by
    rw [hfac.symm]
    exact_mod_cast central_factorial (p-k)
  have hdiv : p ∣ central (p - k) := by
    have hd : p ∣ central (p - k) * (p-k).factorial ^ 2 := by rw [hcp]; exact dvd_mul_right _ _
    rcases (Fact.out : Nat.Prime p).dvd_mul.mp hd with h | h
    · exact h
    · have hb := (Fact.out : Nat.Prime p).dvd_of_dvd_pow h
      rw [(Fact.out : Nat.Prime p).dvd_factorial] at hb
      omega
  obtain ⟨z, hz⟩ := hdiv
  have hnat : z * (p-k).factorial ^ 2 = A * (p + 1).ascFactorial t := by
    apply Nat.mul_left_cancel hp0
    rw [← mul_assoc, ← hz]
    exact hcp
  let K := ZMod p
  let P : K := ((p-k).factorial : ZMod p)
  let F : K := ((k-1).factorial : ZMod p)
  let G : K := ((2*k-1).factorial : ZMod p)
  let T : K := (t.factorial : ZMod p)
  have hf : (A : K) = P * (-1) ^ (k - 1) * F := by
    have h := factorial_reflected (p := p) (k := k - 1) (by omega)
    rw [show p - 1 - (k - 1) = p - k by omega] at h
    exact h
  have hg : (A : K) = -(T * G) := by
    have h := factorial_reflected (p := p) (k := 2*k-1) (by omega)
    have ho : Odd (2*k-1) := ⟨k-1, by omega⟩
    rw [show p - 1 - (2*k-1) = t by dsimp [t]; omega, ho.neg_one_pow] at h
    convert h using 1 <;> ring
  have hAsq : (A : K) ^ 2 = P ^ 2 * F ^ 2 := by
    have hs : ((-1 : K) ^ (k - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm (k-1), pow_mul]; norm_num
    rw [hf, mul_pow, mul_pow, hs, mul_one]
  have he : (z : K) * P ^ 2 = (A : K) * T := by
    have h := congrArg (fun n : ℕ ↦ (n : ZMod p)) hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, asc_factorial_prime_zmod, P, T, K] using h
  have hK : (k : K) ≠ 0 := by
    change (k : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt h0 (by omega)
  have hF0 : F ≠ 0 := factorial_zmod_ne_zero (by omega : k-1 < p)
  have hP0 : P ≠ 0 := factorial_zmod_ne_zero (by omega : p-k < p)
  have hG0 : G ≠ 0 := factorial_zmod_ne_zero (by omega : 2*k-1 < p)
  have hc : (central k : K) * ((k : K) * F) ^ 2 = 2 * (k : K) * G := by
    have hx : central k * k.factorial ^ 2 = (2*k).factorial := by exact_mod_cast central_factorial k
    have h := congrArg (fun n : ℕ ↦ (n : ZMod p)) hx
    have hk1 : k - 1 + 1 = k := by omega
    have h2k : 2*k - 1 + 1 = 2*k := by omega
    have hf1 : k.factorial = k * (k-1).factorial := by
      conv_lhs => rw [← hk1, Nat.factorial_succ, hk1]
    have hf2 : (2*k).factorial = (2*k) * (2*k-1).factorial := by
      conv_lhs => rw [← h2k, Nat.factorial_succ, h2k]
    rw [hf1, hf2] at h
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, F, G, K] using h
  have hcc : (k : K) * central k * F ^ 2 = 2 * G := by
    apply (mul_left_inj' hK).mp
    convert hc using 1 <;> ring
  have hzmod : (k : K) * (central k : K) * z = -2 := by
    apply (mul_right_inj' (show P ^ 2 * F ^ 2 * G ≠ 0 from
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ hF0)) hG0)).mp
    calc
      _ = (k : K) * (central k : K) * ((z : K) * P ^ 2) * F ^ 2 * G := by ring
      _ = ((k : K) * central k * F ^ 2) * (A : K) * (T * G) := by rw [he]; ring
      _ = -(2 * G * (A : K) ^ 2) := by
        rw [hcc, show T * G = -(A : K) by rw [hg, neg_neg]]
        ring
      _ = _ := by rw [hAsq]; ring
  have hrat : Cong p 1 ((k : ℚ) * (central k : ℚ) * z) (-2) := by
    simpa only [Int.cast_natCast, Nat.cast_mul, Int.cast_mul, Int.cast_neg, Int.cast_ofNat] using
      (Cong.of_zmod (p := p) (a := (k * central k * z : ℕ)) (b := -2)
        (by simpa only [Int.cast_natCast, Int.cast_mul, Nat.cast_mul, Int.cast_neg, Int.cast_ofNat, K] using hzmod))
  have hki := integralRat_inv_of_lt (p := p) h0 (show k < p by omega)
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast h0.ne'
  have hrat' : Cong p 1 ((central k : ℚ) * z) (-2 / k) := by
    have h := hrat.mul_div hki
    rw [show (k : ℚ) * central k * z / k = (central k : ℚ) * z by field_simp <;> ring] at h
    exact h
  convert hrat'.mul_prime_pow 1 using 1
  · rw [hz, Nat.cast_mul, pow_one]
    ring
  · rw [pow_one]
    ring

private lemma domb_term_reflect {n k : ℕ} (hk : k ≤ n) :
    dombTerm n (n - k) = dombTerm n k := by
  unfold dombTerm
  rw [Nat.choose_symm hk, Nat.sub_sub_self hk]
  ring

private lemma domb_prime_split {p m : ℕ} (hp : p = 2 * m + 1) :
    (domb p : ℚ) = 2 * central p + 2 * ∑ j ∈ range m, dombTerm p (j + 1) := by
  have hi : (∑ j ∈ range p, dombTerm p j) =
      (∑ j ∈ range (p - 1), dombTerm p (j + 1)) + dombTerm p 0 := by
    have h := sum_range_succ' (dombTerm p) (p - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
  unfold domb
  push_cast
  change (∑ k ∈ range (p + 1), dombTerm p k) = _
  rw [sum_range_succ, hi]
  have hd₀ : dombTerm p 0 = central p := by norm_num [dombTerm, central]
  have hd₁ : dombTerm p p = central p := by norm_num [dombTerm, central]
  rw [hd₀, hd₁, show p - 1 = m + m by omega, sum_range_add]
  have hr : (∑ k ∈ range m, dombTerm p (m + k + 1)) = ∑ k ∈ range m, dombTerm p (k + 1) := by
    rw [← sum_range_reflect (fun j ↦ dombTerm p (m + j + 1)) m]
    refine sum_congr rfl fun k hk ↦ ?_
    have hf := mem_range.mp hk
    rw [show m + (m - 1 - k) + 1 = p - (k + 1) by omega]
    exact domb_term_reflect (by omega)
  rw [hr]
  ring

private lemma domb_prime_term {p m k : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1) (hk : k < m) :
    Cong p 4 (dombTerm p (k + 1)) ((p : ℚ) ^ 3 * (-2 / ((k + 1 : ℕ) : ℚ) ^ 3)) := by
  let R := integralRat p
  let A : ℚ := ((k + 1 : ℕ) : ℚ)
  let C : ℚ := (central (k + 1) : ℚ) * central (p - (k + 1))
  let d : ℚ := ((p - 1).choose k : ℚ) / A
  have hp0 := prime_cast_ne_zero (p := p)
  have hA0 : A ≠ 0 := by dsimp [A]; positivity
  have hAi : A⁻¹ ∈ R := integralRat_inv_of_lt (a := k + 1) (by omega) (by omega)
  have hC : Cong p 1 (C / (p : ℚ)) (-2 / A) := by
    apply Cong.of_mul_prime_pow (h := 1)
    convert complementary_central hp (show 0 < k + 1 by omega) (show k + 1 ≤ m by omega) using 1 <;>
      simp only [A, C, pow_one] <;> field_simp [hp0, hA0] <;> ring
  have hCI := hC.integral_left (R.mul_mem (R.neg_mem (integralRat_nat 2)) hAi)
  have hd : Cong p 1 d ((-1 : ℚ) ^ k / A) :=
    (choose_prime_sub_one (by omega : k < p)).mul_div hAi
  have hdI : (-1 : ℚ) ^ k / A ∈ R := R.mul_mem (R.pow_mem (R.neg_mem R.one_mem) _) hAi
  have he := ((hd.pow hdI 2).mul hC (R.pow_mem hdI 2) hCI).mul_prime_pow 3
  have hchoose := congrArg (fun n : ℕ ↦ (n : ℚ)) (Nat.add_one_mul_choose_eq (p - 1) k)
  rw [show p - 1 + 1 = p by omega] at hchoose
  push_cast at hchoose
  have hpc : (p.choose (k + 1) : ℚ) = (p : ℚ) * d := by
    dsimp only [d]
    rw [← mul_div_assoc]
    apply (eq_div_iff hA0).mpr
    simpa only [A, Nat.cast_add, Nat.cast_one] using hchoose.symm
  convert he using 1
  · rw [dombTerm, hpc]
    dsimp only [C]
    field_simp [hp0]
    <;> ring
  · have hsig : ((-1 : ℚ) ^ k) ^ 2 = 1 := by rw [← pow_mul, Nat.mul_comm k, pow_mul]; norm_num
    rw [div_pow, hsig]
    field_simp [hA0]
    <;> ring

private lemma domb_prime {p m : ℕ} [Fact p.Prime]
    (hp : p = 2 * m + 1) (h5 : 5 ≤ p) :
    Cong p 4 (domb p : ℚ) (4 + 16 / 3 * (p : ℚ) ^ 3 * bernoulli (p - 3)) := by
  have h := Cong.sum (s := range m) (fun k hk ↦ domb_prime_term hp (mem_range.mp hk))
  have hs : Cong p 4 (∑ j ∈ range m, dombTerm p (j + 1))
      ((p : ℚ) ^ 3 * (-2 * harmonic 3 m)) := by
    convert h using 1
    simp only [harmonic, mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  have hH := ((reciprocal_cubes_half hp h5).mul_left ((integralRat p).neg_mem (integralRat_nat 2))).mul_prime_pow 3
  have hC := (central_prime hp h5).mul_left (integralRat_nat 2)
  have hsum := (hs.trans hH).mul_left (integralRat_nat 2)
  rw [domb_prime_split hp]
  convert hC.add hsum using 1 <;> ring

private def weightedKernel (j k : ℕ) : ℚ :=
  (-1) ^ k * (k.choose j : ℚ) * j.choose (k - j) * harmonic 2 (k + 1) / (k + 1)

section WeightedKernelAlgebra

open Polynomial

private def rising {R : Type*} [CommRing R] (a : R) (n : ℕ) : R :=
  ∏ j ∈ range n, (a + (j : R))

variable {R : Type*} [CommRing R]

private lemma rising_add_count (a : R) (n k : ℕ) :
    rising a (n + k) = rising a n * rising (a + (n : R)) k := by
  unfold rising
  rw [prod_range_add]
  congr 1
  exact prod_congr rfl fun j _ ↦ by push_cast; ring

private lemma desc_smeval_neg (a : R) (n : ℕ) :
    (descPochhammer ℤ n).smeval (-a) = (-1 : R) ^ n * rising a n := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [descPochhammer_succ_right, smeval_mul, ih, smeval_sub, smeval_X, smeval_natCast,
      pow_one, pow_zero, nsmul_eq_mul, mul_one, pow_succ]
    unfold rising
    rw [prod_range_succ]
    ring

private lemma rising_vandermonde (a b : R) (n : ℕ) :
    rising (a + b) n = ∑ j ∈ range (n + 1), (n.choose j : R) * rising a j * rising b (n - j) := by
  have h := Ring.descPochhammer_smeval_add (R := R) (r := -a) (s := -b) n (Commute.all _ _)
  rw [← neg_add, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [desc_smeval_neg] at h
  have hsign : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by rw [← mul_pow]; simp
  calc
    _ = (-1 : R) ^ n * ((-1 : R) ^ n * rising (a + b) n) := by rw [← mul_assoc, hsign, one_mul]
    _ = (-1 : R) ^ n * ((-1 : R) ^ n *
          ∑ j ∈ range (n + 1), (n.choose j : R) * rising a j * rising b (n - j)) := by
      apply congrArg (fun x : R ↦ (-1 : R) ^ n * x)
      rw [h, mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have he : (-1 : R) ^ j * (-1 : R) ^ (n - j) = (-1 : R) ^ n := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
      rw [← he]
      ring
    _ = _ := by rw [← mul_assoc, hsign, one_mul]

private lemma rising_reflect (a : R) (n : ℕ) :
    rising (1 - a - (n : R)) n = (-1 : R) ^ n * rising a n := by
  unfold rising
  rw [← prod_range_reflect (fun j ↦ 1 - a - (n : R) + (j : R)) n]
  calc
    _ = ∏ j ∈ range n, (-1 : R) * (a + (j : R)) := by
      refine prod_congr rfl fun j hj ↦ ?_
      have h := mem_range.mp hj
      rw [show n - 1 - j = n - (j + 1) by omega, Nat.cast_sub (by omega : j + 1 ≤ n)]
      push_cast
      ring
    _ = _ := by rw [prod_mul_distrib, prod_const, card_range]

private lemma rising_chu (a c : R) (n : ℕ) :
    (∑ j ∈ range (n + 1), (-1 : R) ^ j * (n.choose j : R) *
      rising a j * rising (c + (j : R)) (n - j)) = rising (c - a) n := by
  calc
    _ = (-1 : R) ^ n * ∑ j ∈ range (n + 1), (n.choose j : R) *
        rising a j * rising (1 - c - (n : R)) (n - j) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
      have hr : rising (c + (j : R)) (n - j) =
          (-1 : R) ^ (n - j) * rising (1 - c - (n : R)) (n - j) := by
        convert (rising_reflect (1 - c - (n : R)) (n - j)) using 2
        rw [Nat.cast_sub hj']
        ring
      have he : (-1 : R) ^ j * (-1 : R) ^ (n - j) = (-1 : R) ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hj']
      rw [hr, ← he]
      ring
    _ = _ := by
      rw [← rising_vandermonde, show a + (1 - c - (n : R)) = 1 - (c - a) - (n : R) by ring,
        rising_reflect, ← mul_assoc, ← mul_pow]
      simp

private lemma swap_triangular {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (n : ℕ) :
    (∑ k ∈ range (n + 1), ∑ j ∈ range (k + 1), f k j) =
      ∑ j ∈ range (n + 1), ∑ k ∈ Ico j (n + 1), f k j := by
  classical
  calc
    _ = ∑ k ∈ range (n + 1), ∑ j ∈ range (n + 1), (if j ≤ k then f k j else 0) := by
      refine sum_congr rfl fun k hk ↦ ?_
      have hkn := mem_range.mp hk
      have hcut := sum_subset (range_mono (show k + 1 ≤ n + 1 by omega))
          (f := fun j ↦ if j ≤ k then f k j else 0) (fun j _ hj ↦ by
            have hn : ¬j ≤ k := by simpa only [mem_range, Nat.lt_succ_iff] using hj
            simp [hn])
      refine (sum_congr rfl (fun j hj ↦ ?_)).trans hcut
      rw [if_pos (Nat.le_of_lt_succ (mem_range.mp hj))]
    _ = ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1), (if j ≤ k then f k j else 0) := sum_comm
    _ = _ := by
      refine sum_congr rfl fun j _ ↦ ?_
      symm
      have hcut := sum_subset (fun k (hk : k ∈ Ico j (n + 1)) ↦ mem_range.mpr (mem_Ico.mp hk).2)
          (f := fun k ↦ if j ≤ k then f k j else 0) (fun k hk hi ↦ by
            have hn : ¬j ≤ k := fun h ↦ hi (mem_Ico.mpr ⟨h, mem_range.mp hk⟩)
            simp [hn])
      refine (sum_congr rfl (fun k hk ↦ ?_)).trans hcut
      rw [if_pos (mem_Ico.mp hk).1]

private lemma rising_column (a c : R) {n k : ℕ} (hk : k ≤ n) :
    (∑ r ∈ Ico k (n + 1), (n.choose r : R) * rising a r * rising (c - a) (n - r) *
        (r.choose k : R)) = (n.choose k : R) * rising a k * rising (c + (k : R)) (n - k) := by
  rw [sum_Ico_eq_sum_range, show n + 1 - k = (n - k) + 1 by omega]
  have hbase : a + (k : R) + (c - a) = c + (k : R) := by ring
  rw [← hbase, rising_vandermonde (a + (k : R)) (c - a), mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have hchoose : (n.choose (k + j) : R) * ((k + j).choose k : R) =
      (n.choose k : R) * ((n - k).choose j : R) := by
    have h := Nat.choose_mul (n := n) (Nat.le_add_right k j)
    rw [Nat.add_sub_cancel_left] at h
    simpa only [Nat.cast_mul] using congrArg (fun t : ℕ ↦ (t : R)) h
  rw [rising_add_count a k j, show n - (k + j) = n - k - j by omega]
  calc
    _ = ((n.choose (k + j) : R) * ((k + j).choose k : R)) *
          (rising a k * (rising (a + (k : R)) j * rising (c - a) (n - k - j))) := by ring
    _ = _ := by rw [hchoose]; ring

/-- Pfaff–Saalschütz after clearing rising-factorial denominators. -/
private lemma rising_saalschuetz (a b c : R) (n : ℕ) :
    let d := 1 + a + b - c - (n : R)
    (∑ k ∈ range (n + 1), (-1 : R) ^ k * (n.choose k : R) * rising a k * rising b k *
        rising (c + (k : R)) (n - k) * rising (d + (k : R)) (n - k)) =
      (-1 : R) ^ n * rising (c - a) n * rising (c - b) n := by
  dsimp only
  let d : R := 1 + a + b - c - (n : R)
  let A := fun r : ℕ ↦ (n.choose r : R) * rising a r * rising (c - a) (n - r)
  let T := fun k : ℕ ↦ (-1 : R) ^ k * rising b k * rising (d + (k : R)) (n - k)
  have hsplit {r k : ℕ} (hk : k ≤ r) (hr : r ≤ n) :
      rising (d + (k : R)) (n - k) = rising (d + (k : R)) (r - k) *
        rising (d + (r : R)) (n - r) := by
    conv_lhs => rw [show n - k = (r - k) + (n - r) by omega, rising_add_count]
    rw [Nat.cast_sub hk, show d + (k : R) + ((r : R) - k) = d + r by ring]
  have hrow (r : ℕ) (hr : r ≤ n) :
      (∑ k ∈ range (r + 1), T k * (r.choose k : R)) =
        rising (d - b) r * rising (d + (r : R)) (n - r) := by
    rw [← rising_chu b d r, sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    dsimp only [T]
    rw [hsplit (Nat.le_of_lt_succ (mem_range.mp hk)) hr]
    ring
  have hreflect (r : ℕ) (hr : r ≤ n) :
      rising (c - a) (n - r) * rising (d - b) r =
        (-1 : R) ^ r * rising (c - a) n := by
    have hd : d - b = 1 - (c - a + ((n - r : ℕ) : R)) - (r : R) := by
      dsimp only [d]
      rw [Nat.cast_sub hr]
      ring
    rw [hd, rising_reflect]
    conv_rhs => rw [show n = (n - r) + r by omega, rising_add_count]
    ring
  calc
    _ = ∑ k ∈ range (n + 1), ∑ r ∈ Ico k (n + 1), A r * (T k * (r.choose k : R)) := by
      refine sum_congr rfl fun k hk ↦ ?_
      have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
      simp only [A]
      calc
        _ = T k * ((n.choose k : R) * rising a k * rising (c + (k : R)) (n - k)) := by
          dsimp only [T, d]
          ring
        _ = _ := by
          rw [← rising_column a c hkn, mul_sum]
          exact sum_congr rfl fun r _ ↦ by ring
    _ = ∑ r ∈ range (n + 1), A r * ∑ k ∈ range (r + 1), T k * (r.choose k : R) := by
      simp only [mul_sum]
      rw [swap_triangular]
    _ = rising (c - a) n * ∑ r ∈ range (n + 1), (-1 : R) ^ r * (n.choose r : R) *
          rising a r * rising (d + (r : R)) (n - r) := by
      rw [mul_sum]
      refine sum_congr rfl fun r hr ↦ ?_
      have hrn := Nat.le_of_lt_succ (mem_range.mp hr)
      rw [hrow r hrn]
      dsimp only [A]
      calc
        _ = (rising (c - a) (n - r) * rising (d - b) r) *
              ((n.choose r : R) * rising a r * rising (d + (r : R)) (n - r)) := by ring
        _ = _ := by rw [hreflect r hrn]; ring
    _ = _ := by
      rw [rising_chu, show d - a = 1 - (c - b) - (n : R) by dsimp only [d]; ring, rising_reflect]
      ring


/-! Coefficients modulo x² and y², using two trivial square-zero extensions. -/

private abbrev DualRat := TrivSqZeroExt ℚ ℚ

private abbrev BivariateDualRat := TrivSqZeroExt DualRat DualRat

private def coeffs (c x y xy : ℚ) : BivariateDualRat :=
  ((c, x), (y, xy))

private def constCoeffs : ℚ →+* BivariateDualRat :=
  (TrivSqZeroExt.inlHom DualRat DualRat).comp (TrivSqZeroExt.inlHom ℚ ℚ)

private lemma constCoeffs_apply (c : ℚ) : constCoeffs c = coeffs c 0 0 0 := rfl

private lemma coeffs_natCast (n : ℕ) : coeffs (n : ℚ) 0 0 0 = (n : BivariateDualRat) :=
  (constCoeffs_apply (n : ℚ)).symm.trans (map_natCast constCoeffs n)

private lemma coeffs_mul (a aX aY aXY b bX bY bXY : ℚ) :
    coeffs a aX aY aXY * coeffs b bX bY bXY =
      coeffs (a * b) (a * bX + aX * b) (a * bY + aY * b) (a * bXY + aX * bY + aY * bX + aXY * b) := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, op_smul_eq_smul, smul_eq_mul,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add] <;>
    dsimp only [coeffs, TrivSqZeroExt.fst, TrivSqZeroExt.snd] <;> ring

private lemma coeffs_add (a aX aY aXY b bX bY bXY : ℚ) :
    coeffs a aX aY aXY + coeffs b bX bY bXY =
      coeffs (a + b) (aX + bX) (aY + bY) (aXY + bXY) := rfl

private lemma coeffs_sum {ι : Type*} (s : Finset ι) (c x y xy : ι → ℚ) :
    (∑ i ∈ s, coeffs (c i) (x i) (y i) (xy i)) =
      coeffs (∑ i ∈ s, c i) (∑ i ∈ s, x i) (∑ i ∈ s, y i) (∑ i ∈ s, xy i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => simp only [sum_insert hi, ih, coeffs_add]

private lemma coeffs_prod_affine {ι : Type*} (s : Finset ι) (c x y : ι → ℚ)
    (hc : ∀ i ∈ s, c i ≠ 0) :
    let C := ∏ i ∈ s, c i
    let X := ∑ i ∈ s, x i / c i
    let Y := ∑ i ∈ s, y i / c i
    let Z := ∑ i ∈ s, x i * y i / (c i) ^ 2
    (∏ i ∈ s, coeffs (c i) (x i) (y i) 0) = coeffs C (C * X) (C * Y) (C * (X * Y - Z)) := by
  classical
  dsimp only
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sum_empty, mul_zero, sub_zero]
    exact (map_one constCoeffs).symm.trans (constCoeffs_apply 1)
  | insert i s hi ih =>
    have hci := hc i (mem_insert_self i s)
    rw [prod_insert hi, ih (fun j hj ↦ hc j (mem_insert_of_mem hj)), coeffs_mul]
    simp only [prod_insert hi, sum_insert hi]
    congr 1 <;> field_simp [hci] <;> ring

private def reciprocalRise (s : ℕ) (c : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ range n, 1 / (c + (i : ℚ)) ^ s

private lemma rising_coeffs (c x y : ℚ) (n : ℕ) (hc : ∀ i < n, c + (i : ℚ) ≠ 0) :
    let C := rising c n
    let H := reciprocalRise 1 c n
    let H2 := reciprocalRise 2 c n
    rising (coeffs c x y 0) n = coeffs C (C * x * H) (C * y * H) (C * x * y * (H ^ 2 - H2)) := by
  simp only [rising, reciprocalRise, pow_one]
  simp_rw [← coeffs_natCast, coeffs_add, add_zero]
  have h := coeffs_prod_affine (range n) (fun i ↦ c + (i : ℚ)) (fun _ ↦ x) (fun _ ↦ y)
    (fun i hi ↦ hc i (mem_range.mp hi))
  dsimp only at h
  rw [h]
  simp_rw [div_eq_mul_inv, one_mul, ← mul_sum]
  congr 1 <;> ring


private lemma coeffs_one : coeffs 1 0 0 0 = 1 :=
  (constCoeffs_apply 1).symm.trans (map_one constCoeffs)

private lemma coeffs_sub (a aX aY aXY b bX bY bXY : ℚ) :
    coeffs a aX aY aXY - coeffs b bX bY bXY =
      coeffs (a - b) (aX - bX) (aY - bY) (aXY - bXY) := rfl

private lemma coeffs_sign (n : ℕ) : coeffs ((-1 : ℚ) ^ n) 0 0 0 = (-1 : BivariateDualRat) ^ n := by
  rw [← constCoeffs_apply, map_pow, map_neg, map_one]

/-- The three normalized parameters are the two first coefficients and the mixed correction. -/
private def productCoeffs (c x y z : ℚ) : BivariateDualRat :=
  coeffs c (c * x) (c * y) (c * (x * y - z))

private lemma productCoeffs_const (c : ℚ) : productCoeffs c 0 0 0 = coeffs c 0 0 0 := by
  simp [productCoeffs]

private lemma productCoeffs_mul (a aX aY aZ b bX bY bZ : ℚ) :
    productCoeffs a aX aY aZ * productCoeffs b bX bY bZ =
      productCoeffs (a * b) (aX + bX) (aY + bY) (aZ + bZ) := by
  simp only [productCoeffs, coeffs_mul]
  congr 1 <;> ring

private lemma rising_productCoeffs (c x y : ℚ) (n : ℕ) (hc : ∀ i < n, c + (i : ℚ) ≠ 0) :
    rising (coeffs c x y 0) n = productCoeffs (rising c n) (x * reciprocalRise 1 c n)
      (y * reciprocalRise 1 c n) (x * y * reciprocalRise 2 c n) := by
  rw [rising_coeffs c x y n hc, productCoeffs]
  congr 1 <;> ring

private lemma reciprocalRise_nat (s a n : ℕ) :
    reciprocalRise s ((a : ℚ) + 1) n = harmonic s (a + n) - harmonic s a := by
  unfold reciprocalRise harmonic
  rw [sum_range_add, add_sub_cancel_left]
  exact sum_congr rfl fun i _ ↦ by push_cast; rw [add_right_comm]

private lemma reciprocalRise_negative (s n : ℕ) :
    reciprocalRise s (-(n : ℚ)) n = ∑ i ∈ range n, 1 / (-((i + 1 : ℕ) : ℚ)) ^ s := by
  unfold reciprocalRise
  rw [← sum_range_reflect (fun i ↦ (1 : ℚ) / (-(n : ℚ) + (i : ℚ)) ^ s) n]
  refine sum_congr rfl fun i hi ↦ ?_
  have hn := mem_range.mp hi
  rw [show n - 1 - i = n - (i + 1) by omega, Nat.cast_sub (by omega : i + 1 ≤ n)]
  ring

private lemma rising_at_nat_coeffs (a n : ℕ) (x y : ℚ) :
    rising (coeffs ((a : ℚ) + 1) x y 0) n =
      productCoeffs (rising ((a : ℚ) + 1) n)
        (x * (harmonic 1 (a + n) - harmonic 1 a)) (y * (harmonic 1 (a + n) - harmonic 1 a))
        (x * y * (harmonic 2 (a + n) - harmonic 2 a)) := by
  rw [rising_productCoeffs _ _ _ _ (fun i _ ↦ by positivity), reciprocalRise_nat, reciprocalRise_nat]

private lemma rising_at_neg_coeffs (n : ℕ) (x y : ℚ) :
    rising (coeffs (-(n : ℚ)) (-x) (-y) 0) n =
      productCoeffs (rising (-(n : ℚ)) n)
        (x * harmonic 1 n) (y * harmonic 1 n) (x * y * harmonic 2 n) := by
  have h₁ : reciprocalRise 1 (-(n : ℚ)) n = -harmonic 1 n := by
    rw [reciprocalRise_negative, harmonic, ← sum_neg_distrib]
    simp only [pow_one, div_neg]
  have h₂ : reciprocalRise 2 (-(n : ℚ)) n = harmonic 2 n := by
    rw [reciprocalRise_negative, harmonic]
    simp only [neg_sq]
  have hn (i : ℕ) (hi : i < n) : -(n : ℚ) + (i : ℚ) ≠ 0 := by
    have hh : (i : ℚ) < (n : ℚ) := by exact_mod_cast hi
    linarith
  rw [rising_productCoeffs _ _ _ _ hn, h₁, h₂]
  congr 1 <;> ring

private def saalschuetzTerm (n k : ℕ) : ℚ :=
  (-1) ^ k * (n.choose k : ℚ) * rising ((n : ℚ) + 1) k * rising ((n : ℚ) + 1) k *
    rising ((k : ℚ) + 1) (n - k) * rising (((n + k + 1 : ℕ) : ℚ) + 1) (n - k)

private def saalschuetzValue (n : ℕ) : ℚ :=
  (-1) ^ n * rising (-(n : ℚ)) n * rising (-(n : ℚ)) n

private def saalschuetzPrefix (s n k : ℕ) : ℚ :=
  harmonic s (n + k) - harmonic s n

private def saalschuetzSuffix (s n k : ℕ) : ℚ :=
  harmonic s (2 * n + 1) - harmonic s (n + k + 1)

private lemma saalschuetz_coeffs (n : ℕ) (aX aY bX bY : ℚ) :
    (∑ k ∈ range (n + 1), productCoeffs (saalschuetzTerm n k)
      ((aX + bX) * (saalschuetzPrefix 1 n k + saalschuetzSuffix 1 n k))
      ((aY + bY) * (saalschuetzPrefix 1 n k + saalschuetzSuffix 1 n k))
      ((aX * aY + bX * bY) * saalschuetzPrefix 2 n k + (aX + bX) * (aY + bY) * saalschuetzSuffix 2 n k)) =
      productCoeffs (saalschuetzValue n) ((aX + bX) * harmonic 1 n) ((aY + bY) * harmonic 1 n)
        ((aX * aY + bX * bY) * harmonic 2 n) := by
  let a := coeffs ((n : ℚ) + 1) aX aY 0
  let b := coeffs ((n : ℚ) + 1) bX bY 0
  have hd (k : ℕ) : (1 : BivariateDualRat) + a + b - 1 - (n : BivariateDualRat) + (k : BivariateDualRat) =
      coeffs (((n + k + 1 : ℕ) : ℚ) + 1) (aX + bX) (aY + bY) 0 := by
    dsimp only [a, b]
    rw [← coeffs_natCast n, ← coeffs_natCast k, ← coeffs_one]
    simp only [coeffs_add, coeffs_sub, zero_add, sub_zero, add_zero, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  have hc (k : ℕ) : (1 : BivariateDualRat) + (k : BivariateDualRat) =
      coeffs ((k : ℚ) + 1) 0 0 0 := by
    rw [← coeffs_natCast k, ← coeffs_one, coeffs_add, add_comm (1 : ℚ), add_zero]
  have ha : (1 : BivariateDualRat) - a = coeffs (-(n : ℚ)) (-aX) (-aY) 0 := by
    dsimp only [a]
    rw [← coeffs_one, coeffs_sub, zero_sub, zero_sub, sub_zero, show 1 - ((n : ℚ) + 1) = -n by ring]
  have hb : (1 : BivariateDualRat) - b = coeffs (-(n : ℚ)) (-bX) (-bY) 0 := by
    dsimp only [b]
    rw [← coeffs_one, coeffs_sub, zero_sub, zero_sub, sub_zero, show 1 - ((n : ℚ) + 1) = -n by ring]
  have h := rising_saalschuetz a b (1 : BivariateDualRat) n
  dsimp only at h
  convert h using 1
  · refine sum_congr rfl fun k hk ↦ ?_
    have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [hd, hc, ← coeffs_sign k, ← coeffs_natCast (n.choose k)]
    dsimp only [a, b]
    simp only [rising_at_nat_coeffs]
    simp only [← productCoeffs_const, productCoeffs_mul]
    rw [show n + k + 1 + (n - k) = 2 * n + 1 by omega]
    simp only [saalschuetzTerm, saalschuetzPrefix, saalschuetzSuffix]
    congr 1 <;> ring
  · rw [ha, hb, rising_at_neg_coeffs, rising_at_neg_coeffs, ← coeffs_sign]
    rw [← productCoeffs_const, productCoeffs_mul, productCoeffs_mul]
    simp only [saalschuetzValue, zero_add]
    congr 1 <;> ring


private lemma rising_factorial_ratio (a n : ℕ) :
    rising ((a : ℚ) + 1) n = ((a + n).factorial : ℚ) / (a.factorial : ℚ) := by
  have h := rising_add_count (1 : ℚ) a n
  change rise 1 (a + n) = rise 1 a * rising (1 + (a : ℚ)) n at h
  rw [rise_one, rise_one, add_comm (1 : ℚ)] at h
  exact (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans h.symm)

private def kernelBase (n k : ℕ) : ℚ :=
  (-1) ^ (n + k) * ((n + k).choose n : ℚ) * (n.choose k : ℚ) / ((n + k + 1 : ℕ) : ℚ)

private def kernelMass (n : ℕ) : ℚ :=
  1 / ((central n : ℚ) * (2 * (n : ℚ) + 1))

private def kernelScale (n : ℕ) : ℚ :=
  (-1) ^ n * ((2 * n + 1).factorial : ℚ)

private lemma kernelScale_ne_zero (n : ℕ) : kernelScale n ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)

private lemma saalschuetzTerm_scaled (n k : ℕ) (hk : k ≤ n) :
    saalschuetzTerm n k = kernelScale n * kernelBase n k := by
  have hc : ((n + k).choose n : ℚ) * (n.factorial : ℚ) * (k.factorial : ℚ) = ((n + k).factorial : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n k)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  have hc0 : ((n + k).choose n : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right n k)).ne'
  have hsign : (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n + k) = (-1 : ℚ) ^ k := by
    rw [pow_add, ← mul_assoc, ← mul_pow]
    norm_num
  have hscaled : kernelScale n * kernelBase n k =
      (-1 : ℚ)^k * ((2 * n + 1).factorial : ℚ) * ((n + k).choose n : ℚ) * (n.choose k : ℚ) /
        ((n + k + 1 : ℕ) : ℚ) := by
    unfold kernelScale kernelBase
    rw [← hsign]
    ring
  rw [hscaled, saalschuetzTerm]
  simp only [rising_factorial_ratio]
  rw [Nat.add_sub_of_le hk, show n + k + 1 + (n - k) = 2 * n + 1 by omega,
    Nat.factorial_succ (n + k), Nat.cast_mul, ← hc]
  have hn0 : (n.factorial : ℚ) ≠ 0 := by positivity
  have hk0 : (k.factorial : ℚ) ≠ 0 := by positivity
  have hnk0 : ((n + k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp [hn0, hk0, hnk0, hc0] <;> ring

private lemma saalschuetzValue_scaled (n : ℕ) : saalschuetzValue n = kernelScale n * kernelMass n := by
  have hr := rising_reflect (1 : ℚ) n
  change rising (1 - 1 - (n : ℚ)) n = (-1 : ℚ) ^ n * rise 1 n at hr
  rw [sub_self, zero_sub, rise_one] at hr
  have hsig : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hC : (central n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero n)
  have hn : 2 * (n : ℚ) + 1 ≠ 0 := by positivity
  rw [saalschuetzValue, hr, kernelScale, kernelMass, Nat.factorial_succ, Nat.cast_mul, ← central_factorial]
  rw [show (-1 : ℚ) ^ n * ((-1 : ℚ) ^ n * (n.factorial : ℚ)) * ((-1 : ℚ) ^ n * (n.factorial : ℚ)) =
      (-1 : ℚ) ^ n * (n.factorial : ℚ) ^ 2 by
    calc
      _ = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ n) * ((-1 : ℚ) ^ n * (n.factorial : ℚ) ^ 2) := by ring
      _ = _ := by rw [hsig, one_mul]]
  push_cast
  field_simp [hC, hn]

private def kernelLinear (n k : ℕ) : ℚ :=
  saalschuetzPrefix 1 n k + saalschuetzSuffix 1 n k

private lemma kernel_coeffs (n : ℕ) (aX aY bX bY : ℚ) :
    (∑ k ∈ range (n + 1), productCoeffs (kernelBase n k)
      ((aX + bX) * kernelLinear n k) ((aY + bY) * kernelLinear n k)
      ((aX * aY + bX * bY) * saalschuetzPrefix 2 n k + (aX + bX) * (aY + bY) * saalschuetzSuffix 2 n k)) =
      productCoeffs (kernelMass n) ((aX + bX) * harmonic 1 n) ((aY + bY) * harmonic 1 n)
        ((aX * aY + bX * bY) * harmonic 2 n) := by
  have hs : (∑ k ∈ range (n + 1), productCoeffs (kernelScale n * kernelBase n k)
      ((aX + bX) * kernelLinear n k) ((aY + bY) * kernelLinear n k)
      ((aX * aY + bX * bY) * saalschuetzPrefix 2 n k + (aX + bX) * (aY + bY) * saalschuetzSuffix 2 n k)) =
      productCoeffs (kernelScale n * kernelMass n) ((aX + bX) * harmonic 1 n) ((aY + bY) * harmonic 1 n)
        ((aX * aY + bX * bY) * harmonic 2 n) := by
    rw [← saalschuetzValue_scaled]
    convert saalschuetz_coeffs n aX aY bX bY using 1
    refine sum_congr rfl fun k hk ↦ ?_
    rw [saalschuetzTerm_scaled n k (Nat.le_of_lt_succ (mem_range.mp hk)), kernelLinear]
  have h := congrArg (fun t : BivariateDualRat ↦ productCoeffs (kernelScale n)⁻¹ 0 0 0 * t) hs
  simpa only [mul_sum, productCoeffs_mul, ← mul_assoc, inv_mul_cancel₀ (kernelScale_ne_zero n),
    one_mul, zero_add] using h

private lemma kernel_harmonic_eval (n : ℕ) :
    (∑ k ∈ range (n + 1), kernelBase n k * harmonic 2 (n + k + 1)) =
      kernelMass n * (harmonic 2 n + (2 * harmonic 1 n - harmonic 1 (2 * n + 1)) ^ 2 / 2 +
        harmonic 2 (2 * n + 1) / 2) := by
  let M := harmonic 1 (2 * n + 1) - harmonic 1 n
  let A := harmonic 2 n
  let B := harmonic 2 (2 * n + 1)
  let f := kernelLinear n
  let P := saalschuetzPrefix 2 n
  let V := saalschuetzSuffix 2 n
  let w := kernelBase n
  have hdiag := kernel_coeffs n 0 0 1 1
  have hmix := kernel_coeffs n 1 0 0 1
  simp only [zero_add, add_zero, mul_zero, zero_mul, one_mul, sub_zero, productCoeffs, coeffs_sum]
    at hdiag hmix
  have h0 := congrArg (fun t : BivariateDualRat ↦ t.fst.fst) hdiag
  have h1 := congrArg (fun t : BivariateDualRat ↦ t.fst.snd) hdiag
  have h2 := congrArg (fun t : BivariateDualRat ↦ t.snd.snd) hdiag
  have h3 := congrArg (fun t : BivariateDualRat ↦ t.snd.snd) hmix
  dsimp only [coeffs, TrivSqZeroExt.fst, TrivSqZeroExt.snd] at h0 h1 h2 h3
  change (∑ k ∈ range (n + 1), w k) = kernelMass n at h0
  change (∑ k ∈ range (n + 1), w k * f k) = kernelMass n * harmonic 1 n at h1
  change (∑ k ∈ range (n + 1), w k * (f k * f k - (P k + V k))) =
    kernelMass n * (harmonic 1 n * harmonic 1 n - A) at h2
  change (∑ k ∈ range (n + 1), w k * (f k * f k - V k)) =
    kernelMass n * (harmonic 1 n * harmonic 1 n) at h3
  calc
    _ = (∑ k ∈ range (n + 1), w k * (f k * f k - V k)) -
          (∑ k ∈ range (n + 1), w k * (f k * f k - (P k + V k))) / 2 -
          M * (∑ k ∈ range (n + 1), w k * f k) +
          ((M ^ 2 + A + B) / 2) * (∑ k ∈ range (n + 1), w k) := by
      simp only [sum_div, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      have h (s : ℕ) : harmonic s (n + k + 1) = harmonic s (n + k) + 1 / ((n + k + 1 : ℕ) : ℚ) ^ s := by
        unfold harmonic
        rw [sum_range_succ]
      have hf : f k = M - 1 / ((n + k + 1 : ℕ) : ℚ) := by
        dsimp only [f, M, kernelLinear, saalschuetzPrefix, saalschuetzSuffix]
        rw [h 1, pow_one]
        ring
      have hPV : P k + V k = B - A - 1 / ((n + k + 1 : ℕ) : ℚ) ^ 2 := by
        dsimp only [P, V, A, B, saalschuetzPrefix, saalschuetzSuffix]
        rw [h 2]
        ring
      have hV : V k = B - harmonic 2 (n + k + 1) := rfl
      rw [hf, hPV, hV, one_div, one_div, ← inv_pow]
      change w k * _ = _
      ring
    _ = _ := by rw [h3, h2, h1, h0]; dsimp only [M, A, B]; ring

-- The rational identity (2.9) in the second Mao paper.
private lemma weighted_kernel_sum (j : ℕ) :
    (central j : ℚ) * (∑ k ∈ Icc j (2 * j), weightedKernel j k) =
      (harmonic 2 j + (2 * harmonic 1 j - harmonic 1 (2 * j + 1)) ^ 2 / 2 +
        harmonic 2 (2 * j + 1) / 2) / (2 * (j : ℚ) + 1) := by
  have hI : Icc j (2 * j) = Ico j (2 * j + 1) := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  have h : (∑ k ∈ Icc j (2 * j), weightedKernel j k) =
      ∑ k ∈ range (j + 1), kernelBase j k * harmonic 2 (j + k + 1) := by
    rw [hI, sum_Ico_eq_sum_range, show 2 * j + 1 - j = j + 1 by omega]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [weightedKernel, kernelBase, Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_one]
    ring
  have hc0 : (central j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero j)
  have hk0 : 2 * (j : ℚ) + 1 ≠ 0 := by positivity
  rw [h, kernel_harmonic_eval, kernelMass]
  field_simp [hc0, hk0]


end WeightedKernelAlgebra

private lemma reciprocal_pow_integral {p a : ℕ} [Fact p.Prime] (ha : 0 < a) (hap : a < p)
    (s : ℕ) : 1 / (a : ℚ) ^ s ∈ integralRat p := by
  rw [one_div, ← inv_pow]
  exact (integralRat p).pow_mem (integralRat_inv_of_lt ha hap) s

private lemma harmonic_integral {p n : ℕ} [Fact p.Prime] (hn : n < p) (s : ℕ) :
    harmonic s n ∈ integralRat p := by
  refine (integralRat p).sum_mem fun i hi ↦ ?_
  have hin := mem_range.mp hi
  exact reciprocal_pow_integral (by omega) (by omega) s

private lemma Cong.mul_vanishing {p n m : ℕ} [Fact p.Prime] {a b : ℚ}
    (ha : Cong p n a 0) (hb : Cong p m b 0) : Cong p (n + m) (a * b) 0 := by
  simpa only [Cong, sub_zero, pow_add, mul_div_mul_comm] using (integralRat p).mul_mem ha hb

private lemma Cong.prime_multiple {p n : ℕ} [Fact p.Prime] {a : ℚ}
    (ha : a ∈ integralRat p) : Cong p n ((p : ℚ) ^ n * a) 0 := by
  simpa only [Nat.add_zero, mul_zero] using (Cong.of_integral ha).mul_prime_pow n

private def expThree (x : ℚ) : ℚ := x + x ^ 2 / 2 + x ^ 3 / 6

private lemma exp_three_cong {p n : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) {x y : ℚ}
    (h : Cong p n x y) (hy : y ∈ integralRat p) : Cong p n (expThree x) (expThree y) := by
  let R := integralRat p
  have h₂ := integralRat_inv_of_lt (p := p) (a := 2) (by omega) (by omega)
  have h₃ := integralRat_inv_of_lt (p := p) (a := 3) (by omega) (by omega)
  have h₆ : (6 : ℚ)⁻¹ ∈ R := by convert R.mul_mem h₂ h₃ using 1 <;> norm_num
  exact (h.add ((h.pow hy 2).mul_div h₂)).add ((h.pow hy 3).mul_div h₆)

private lemma exp_three_log_three {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) {x : ℚ}
    (hx : Cong p 1 x 0) : Cong p 4 (expThree (logThree x)) x := by
  let R := integralRat p
  let a := x / (p : ℚ)
  have ha : a ∈ R := by simpa only [a, Cong, sub_zero, pow_one] using hx
  have hxI : x ∈ R := hx.integral_left R.zero_mem
  have hx' : x = (p : ℚ) * a := by
    dsimp only [a]
    rw [mul_comm, div_mul_cancel₀ _ (prime_cast_ne_zero (p := p))]
  have h₂ := integralRat_inv_of_lt (p := p) (a := 2) (by omega) (by omega)
  have h₃ := integralRat_inv_of_lt (p := p) (a := 3) (by omega) (by omega)
  have hd : (1296 : ℚ)⁻¹ ∈ R := by convert R.pow_mem (R.mul_mem h₂ h₃) 4 using 1 <;> norm_num
  apply Cong.of_error (t := a^4 * (8*x^5-36*x^4+126*x^3-171*x^2+162*x+270) / 1296)
  · rw [logThree, expThree, hx']
    ring
  · simp only [div_eq_mul_inv]
    apply_rules [R.mul_mem, R.add_mem, R.sub_mem, R.pow_mem, integralRat_nat, hxI, ha, hd]

private lemma exp_three_series {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) {a b c : ℚ}
    (ha : a ∈ integralRat p) (hb : b ∈ integralRat p) (hc : c ∈ integralRat p) :
    Cong p 4 (expThree ((p : ℚ) * a + (p : ℚ)^2 * b + (p : ℚ)^3 * c))
      ((p : ℚ)*a + (p : ℚ)^2 * (b + a^2/2) + (p : ℚ)^3 * (c + a*b + a^3/6)) := by
  let R := integralRat p
  let d := b + (p : ℚ) * c
  let z := a + (p : ℚ) * d
  have h₂ := integralRat_inv_of_lt (p := p) (a := 2) (by omega) (by omega)
  have h₃ := integralRat_inv_of_lt (p := p) (a := 3) (by omega) (by omega)
  have h₆ : (6 : ℚ)⁻¹ ∈ R := by convert R.mul_mem h₂ h₃ using 1 <;> norm_num
  have hd : d ∈ R := R.add_mem hb (R.mul_mem (integralRat_nat p) hc)
  have hz : z ∈ R := R.add_mem ha (R.mul_mem (integralRat_nat p) hd)
  apply Cong.of_error (t := (d^2+2*a*c)/2 + d*(z^2+a*z+a^2)/6)
  · dsimp only [expThree, d, z]
    ring
  · simp only [div_eq_mul_inv]
    apply_rules [R.mul_mem, R.add_mem, R.pow_mem, integralRat_nat, ha, hb, hc, hd, hz, h₂, h₆]

private lemma signed_central_product {p m : ℕ} (hp : p = 2 * m + 1) :
    (∏ k ∈ range m, (1 + (p : ℚ) * (-1 / ((k + 1 : ℕ) : ℚ)))) = (-1 : ℚ) ^ m * central m := by
  have hpq : (p : ℚ) = 2 * (m : ℚ) + 1 := by exact_mod_cast hp
  have hf0 : (m.factorial : ℚ) ≠ 0 := by positivity
  simp_rw [← mul_div_assoc, mul_neg_one]
  rw [product_shift, show (1 : ℚ) + -(p : ℚ) = -((2 * m : ℕ) : ℚ) by
    rw [hpq]; push_cast; ring, rise_neg_nat _ m (by omega), mul_div_cancel_right₀ _ hf0, central]

private lemma central_midpoint_square {p m : ℕ} [Fact p.Prime]
    (hp : p = 2 * m + 1) (h5 : 5 ≤ p) :
    Cong p 4 ((central m : ℚ)^2)
      (1 - 2 * (p : ℚ) * harmonic 1 m +
        (p : ℚ)^2 * (2 * harmonic 1 m ^ 2 - harmonic 2 m) +
        (p : ℚ)^3 * (-2 / 3 * harmonic 3 m + 2 * harmonic 1 m * harmonic 2 m - 4 / 3 * harmonic 1 m ^ 3)) := by
  let R := integralRat p
  let T := (-1 : ℚ) ^ m * (central m : ℚ)
  let a := -2 * harmonic 1 m
  let b := -harmonic 2 m
  let c := -2 / 3 * harmonic 3 m
  have hm : m < p := by omega
  have ht : Cong p 1 T 1 := by
    rw [show T = (-1 : ℚ) ^ m * (central m : ℚ) by rfl, ← signed_central_product hp]
    apply first_order_product
    intro i hi
    have hi' := mem_range.mp hi
    rw [neg_div]
    simpa only [pow_one] using R.neg_mem (reciprocal_pow_integral (by omega) (by omega) 1)
  have htsq : T ^ 2 = (central m : ℚ)^2 := by
    dsimp only [T]
    rw [mul_pow, ← pow_mul, Nat.mul_comm m, pow_mul]
    norm_num
  have hta : (T - 1) / (p : ℚ) ∈ R := by simpa only [Cong, pow_one] using ht
  have hta' : (p : ℚ) * ((T - 1) / (p : ℚ)) = T - 1 := by
    rw [mul_comm, div_mul_cancel₀ _ (prime_cast_ne_zero (p := p))]
  have hmul := log_three_mul h5 hta hta
  rw [hta', show 1 + (T - 1) = T by ring, ← pow_two] at hmul
  have hlog := log_three_harmonic h5 hm (R.neg_mem R.one_mem)
  rw [signed_central_product hp] at hlog
  have hseries : Cong p 4 (logThree (T^2 - 1)) ((p : ℚ)*a + (p : ℚ)^2*b + (p : ℚ)^3*c) := by
    refine hmul.trans ?_
    convert hlog.add hlog using 1 <;> dsimp only [T,a,b,c] <;> ring
  have xzero : Cong p 1 (T^2 - 1) 0 := by
    simpa only [one_pow, sub_self] using (ht.pow R.one_mem 2).sub (Cong.refl 1)
  have ha : a ∈ R := R.mul_mem (R.neg_mem (integralRat_nat 2)) (harmonic_integral hm 1)
  have hb : b ∈ R := R.neg_mem (harmonic_integral hm 2)
  have h₃ := integralRat_inv_of_lt (p := p) (a := 3) (by omega) (by omega)
  have hc : c ∈ R := R.mul_mem (R.mul_mem (R.neg_mem (integralRat_nat 2)) h₃) (harmonic_integral hm 3)
  have hI : (p : ℚ)*a + (p : ℚ)^2*b + (p : ℚ)^3*c ∈ R := by
    apply_rules [R.add_mem, R.mul_mem, R.pow_mem, integralRat_nat, ha, hb, hc]
  have h := (exp_three_log_three h5 xzero).symm.trans
    ((exp_three_cong h5 hseries hI).trans (exp_three_series h5 ha hb hc))
  rw [htsq] at h
  convert h.add (Cong.refl (1 : ℚ)) using 1 <;> (try dsimp only [a, b, c]) <;> ring

private lemma harmonic_succ (s n : ℕ) :
    harmonic s (n + 1) = harmonic s n + 1 / ((n + 1 : ℕ) : ℚ)^s := by
  unfold harmonic
  rw [sum_range_succ]

private lemma weighted_midpoint_exact {p m : ℕ} (hp : p = 2*m+1) (hm : 0 < m) :
    let C := (central m : ℚ)
    let L := 2 * harmonic 1 m - harmonic 1 (p - 1)
    (p : ℚ)^3 * (C * ∑ k ∈ Icc m (p - 2), weightedKernel m k) =
      1 - C^2 - (p : ℚ) * L + (p : ℚ)^2 * (harmonic 2 m + L^2/2 + (1/2-C^2)*harmonic 2 (p-1)) := by
  dsimp only
  let C := (central m : ℚ)
  have hpq : (2 * (m : ℚ) + 1) = (p : ℚ) := by exact_mod_cast hp.symm
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hIp : Icc m (2*m) = insert (2*m) (Icc m (p - 2)) := by
    ext k
    simp only [mem_Icc, mem_insert]
    omega
  have hn : 2*m ∉ Icc m (p-2) := by simp only [mem_Icc]; omega
  have hsign : (-1 : ℚ) ^ (2*m) = 1 := by rw [pow_mul]; norm_num
  have hterm : C * weightedKernel m (2*m) = C^2 * harmonic 2 p / (p : ℚ) := by
    unfold weightedKernel
    rw [show 2*m-m=m by omega, Nat.choose_self, hsign, one_mul, Nat.cast_one, mul_one, ← hp]
    change C * (C * harmonic 2 p / ((2 * m : ℕ) + 1 : ℚ)) = _
    push_cast
    rw [hpq]
    ring
  have hsucc (s : ℕ) : harmonic s p = harmonic s (p-1) + 1 / (p : ℚ)^s := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ p by omega)] using harmonic_succ s (p-1)
  have h := weighted_kernel_sum m
  change C * (∑ k ∈ Icc m (2*m), weightedKernel m k) = _ at h
  rw [hIp, sum_insert hn, mul_add, hterm, ← hp, hpq, hsucc 1, hsucc 2, pow_one] at h
  rw [eq_sub_of_add_eq' h]
  field_simp [hp0]
  <;> ring

private lemma reciprocal_sum_half_mod {p m : ℕ} [Fact p.Prime]
    (hp : p = 2*m+1) (h5 : 5 ≤ p) : Cong p 1 (harmonic 1 m) (-2 * fermatQuotient p) := by
  let R := integralRat p
  let q := fermatQuotient p
  let B := bernoulli (p-3)
  have hq : q ∈ R := fermatQuotient_integral (by omega)
  have hB : B ∈ R := bernoulli_integral (by omega)
  have h₂ := integralRat_inv_of_lt (p := p) (a := 2) (by omega) (by omega)
  have h₃ := integralRat_inv_of_lt (p := p) (a := 3) (by omega) (by omega)
  have h12 : (12 : ℚ)⁻¹ ∈ R := by convert R.mul_mem (R.pow_mem h₂ 2) h₃ using 1 <;> norm_num
  have hI : q^2 - 2 / 3 * (p : ℚ)*q^3 - 7 / 12 * (p : ℚ)*B ∈ R := by
    simp only [div_eq_mul_inv]
    apply_rules [R.sub_mem, R.mul_mem, R.pow_mem, integralRat_nat, hq, hB, h₃, h12]
  refine ((reciprocal_sum_half hp h5).descend (by omega)).trans ?_
  convert (Cong.refl (-2*q)).add (Cong.prime_multiple (n := 1) hI) using 1 <;>
    simp only [pow_one, add_zero, q, B] <;> ring

private lemma weighted_kernel_boundary {p m : ℕ} [Fact p.Prime]
    (hp : p = 2 * m + 1) (h7 : 7 ≤ p) :
    Cong p 1 ((central m : ℚ) * ∑ k ∈ Icc m (p - 2), weightedKernel m k)
      (-32 / 3 * fermatQuotient p ^ 3 + 8 / 3 * bernoulli (p - 3)) := by
  let R := integralRat p
  let C := (central m : ℚ)
  let q := fermatQuotient p
  let B := bernoulli (p - 3)
  let H := harmonic 1 m
  let J := harmonic 2 m
  let K := harmonic 3 m
  let F := harmonic 1 (p - 1)
  let G := harmonic 2 (p - 1)
  have h5 : 5 ≤ p := by omega
  have hm : m < p := by omega
  have h₂ := integralRat_inv_of_lt (p := p) (a := 2) (by omega) (by omega)
  have h₃ := integralRat_inv_of_lt (p := p) (a := 3) (by omega) (by omega)
  have hB : B ∈ R := bernoulli_integral (by omega)
  have hq : q ∈ R := fermatQuotient_integral (by omega)
  have hHI : H ∈ R := harmonic_integral hm 1
  have h2HI : 2 * H ∈ R := by simpa only [Nat.cast_ofNat] using R.mul_mem (integralRat_nat 2) hHI
  have hPart (a : ℚ) (ha : a ∈ R) (n : ℕ) :
      Cong p n ((p : ℚ)^n * a) 0 := Cong.prime_multiple ha
  have hF := reciprocal_sum_full hp h5
  have hG := reciprocal_squares_full hp h5
  have hJ := reciprocal_squares_half hp h5
  have hK := reciprocal_cubes_half hp h5
  have hH := reciprocal_sum_half_mod hp h5
  have hF0 : Cong p 2 F 0 := (hF.descend (by omega)).trans
    (by convert hPart (-(B/3)) (R.neg_mem (R.mul_mem hB h₃)) 2 using 1 <;> ring)
  have hG0 : Cong p 1 G 0 := (hG.descend (by omega)).trans
    (by convert hPart (2/3*B) (R.mul_mem (R.mul_mem (integralRat_nat 2) h₃) hB) 1 using 1 <;>
      rw [pow_one] <;> ring)
  have hJ0 : Cong p 1 J 0 := (hJ.descend (by omega)).trans
    (by convert hPart (7/3*B) (R.mul_mem (R.mul_mem (integralRat_nat 7) h₃) hB) 1 using 1 <;>
      rw [pow_one] <;> ring)
  have hC := central_midpoint_square hp h5
  have hC0 : Cong p 1 (C^2 - 1) 0 := by
    have hchoose := choose_prime_sub_one (p := p) (k := m) hm
    rw [show p-1 = 2*m by omega, ← central] at hchoose
    have hI : (-1 : ℚ)^m ∈ R := R.pow_mem (R.neg_mem R.one_mem) m
    have hs : ((-1 : ℚ)^m)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    simpa only [C, hs, sub_self] using (hchoose.pow hI 2).sub (Cong.refl 1)
  have hFG : Cong p 2 (((1/2-C^2)*G : ℚ)) (-(G/2)) := by
    convert (hC0.mul_vanishing hG0).neg.add (Cong.refl (-(G/2))) using 1 <;> ring
  have hL0 : Cong p 2 (2*H-F) (2*H) := by
    simpa only [sub_zero] using (Cong.refl (2*H)).sub hF0
  have hL : Cong p 2 ((2*H-F)^2/2) (2*H^2) := by
    convert (hL0.pow h2HI 2).mul_div h₂ using 1 <;> ring
  apply Cong.of_mul_prime_pow (h := 3)
  rw [weighted_midpoint_exact hp (by omega)]
  have hreduced : Cong p 4
      (1-C^2-(p : ℚ)*(2*H-F)+(p : ℚ)^2*(J+(2*H-F)^2/2+(1/2-C^2)*G))
      ((p : ℚ)*F + 2*(p : ℚ)^2*J - (p : ℚ)^2*G/2 +
        (p : ℚ)^3*(2/3*K - 2*H*J + 4/3*H^3)) := by
    convert ((hC.neg.add (Cong.refl (1-(p : ℚ)*(2*H-F)))).add
      (((Cong.refl J).add (hL.add hFG)).mul_prime_pow 2)) using 1 <;>
      dsimp only [C,H,J,K,F,G] <;> ring
  refine hreduced.trans ?_
  have hh := (hH.pow (R.mul_mem (R.neg_mem (integralRat_nat 2)) hq) 3)
  have h₄₃ : (4 / 3 : ℚ) ∈ R := R.mul_mem (integralRat_nat 4) h₃
  have h₂₃ : (2 / 3 : ℚ) ∈ R := R.mul_mem (integralRat_nat 2) h₃
  have hHJ : Cong p 1 (2*H*J) 0 := by
    simpa only [mul_zero] using hJ0.mul_left h2HI
  have hlast := (((hK.mul_left h₂₃).sub hHJ).add (hh.mul_left h₄₃)).mul_prime_pow 3
  have hadd := ((hF.mul_prime_pow 1).add ((hJ.mul_left (integralRat_nat 2)).mul_prime_pow 2)).sub
    ((hG.mul_div h₂).mul_prime_pow 2)
  convert hadd.add hlast using 1 <;> simp only [pow_one, H,J,K,F,G,B,q] <;> ring


private lemma inverse_reflect_mod {p a : ℕ} [Fact p.Prime] (ha : 0 < a) (hap : a < p) :
    Cong p 1 (1 / ((p - a : ℕ) : ℚ)) (-(1 / (a : ℚ))) := by
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb0 : ((p - a : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show p - a ≠ 0 by omega)
  refine Cong.of_error (t := (a : ℚ)⁻¹ * ((p - a : ℕ) : ℚ)⁻¹) ?_
    ((integralRat p).mul_mem (integralRat_inv_of_lt ha hap)
      (integralRat_inv_of_lt (by omega) (by omega)))
  rw [pow_one]
  field_simp [ha0, hb0]
  rw [Nat.cast_sub hap.le]
  ring

private lemma fermat_inverse_power {p a s : ℕ} [Fact p.Prime]
    (ha : 0 < a) (hap : a < p) (hs : s ≤ p - 1) :
    Cong p 1 (1 / (a : ℚ)^s) ((a : ℚ)^(p - 1 - s)) := by
  have h := fermat_rat ha hap
  rw [show p - 1 = (p-1-s) + s by omega, pow_add] at h
  have haI : ((a : ℚ)^s)⁻¹ ∈ integralRat p := by
    simpa only [one_div] using reciprocal_pow_integral ha hap s
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  simpa only [mul_div_cancel_right₀ _ (pow_ne_zero s ha0)] using
    (h.mul_div haI).symm

private lemma power_sum_mod {p : ℕ} [Fact p.Prime] (e : ℕ) :
    Cong p 1 (∑ j ∈ range (p - 1), (((j + 1 : ℕ) : ℚ)^e))
      (if p - 1 ∣ e then -1 else 0) := by
  let F := ZMod p
  have hp2 := (Fact.out : Nat.Prime p).two_le
  have hpos (u : Fˣ) : 0 < (u : F).val :=
    Nat.pos_of_ne_zero (fun h ↦ Units.ne_zero u ((ZMod.val_eq_zero (u : F)).mp h))
  have hzmod : (∑ j ∈ range (p - 1), (((j + 1 : ℕ) : F)^e)) =
      ∑ u : Fˣ, (u ^ e : F) := by
    symm
    refine sum_bij (fun u (_ : u ∈ (univ : Finset Fˣ)) ↦ (u : F).val - 1) ?_ ?_ ?_ ?_
    · intro u _
      have hval : (u : F).val < p := ZMod.val_lt (u : F)
      exact mem_range.mpr (by omega)
    · intro u _ v _ huv
      have hu := hpos u
      have hv := hpos v
      apply Units.ext
      rw [← ZMod.natCast_zmod_val (u : F), ← ZMod.natCast_zmod_val (v : F)]
      congr 1
      omega
    · intro j hj
      have hjp : j + 1 < p := by have := mem_range.mp hj; omega
      have hjz : ((j + 1 : ℕ) : F) ≠ 0 := by
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) hjp
      refine ⟨Units.mk0 _ hjz, mem_univ _, ?_⟩
      change (((j + 1 : ℕ) : F).val - 1) = j
      rw [ZMod.val_cast_of_lt hjp]
      omega
    · intro u _
      rw [Nat.sub_add_cancel (hpos u), ZMod.natCast_zmod_val]
  have hpow := FiniteField.sum_pow_units F e
  rw [ZMod.card] at hpow
  have hz := hzmod.trans hpow
  have h := Cong.of_zmod (p := p)
    (a := ((∑ j ∈ range (p - 1), ((j + 1)^e : ℕ)) : ℤ))
    (b := if p - 1 ∣ e then -1 else 0) (by exact_mod_cast hz)
  exact_mod_cast h

private lemma prime_weight_three_power_sum {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p)
    {k : ℕ} (hk : k < p - 1) :
    Cong p 1 (∑ j ∈ range (p-1), (((j+1 : ℕ) : ℚ)^((p-3)+(p-1-k))))
      (if k = p-3 then -1 else 0) := by
  have hd : p - 1 ∣ (p - 3) + (p - 1 - k) ↔ k = p - 3 := by
    constructor
    · rintro ⟨l, hl⟩
      have hl2 : l < 2 := by
        by_contra! h
        have := Nat.mul_le_mul_left (p-1) h
        omega
      have hl0 : l ≠ 0 := by rintro rfl; simp at hl; omega
      have hl1 : l = 1 := by omega
      rw [hl1, mul_one] at hl
      omega
    · rintro rfl
      rw [show p - 3 + (p - 1 - (p - 3)) = p - 1 by omega]
  simpa only [hd] using power_sum_mod (p := p) ((p-3)+(p-1-k))

private lemma harmonic_full_one_two {p m : ℕ} [Fact p.Prime] (hp : p = 2*m+1) (h5 : 5 ≤ p) :
    Cong p 1 (∑ j ∈ range (p-1), harmonic 1 j / (((j+1 : ℕ) : ℚ)^2)) (bernoulli (p-3)) := by
  let R := integralRat p
  let B := bernoulli (p-3)
  let c (k : ℕ) : ℚ := bernoulli k * ((p-1).choose k : ℚ) / ((p-1 : ℕ) : ℚ)
  let e (k : ℕ) := (p - 3) + (p - 1 - k)
  have hfirst : Cong p 1 (∑ j ∈ range (p-1), harmonic 1 j / (((j+1 : ℕ) : ℚ)^2))
    (∑ j ∈ range (p-1), (∑ i ∈ range (j+1), (i : ℚ)^(p-2)) * (((j+1 : ℕ) : ℚ)^(p-3))) := by
    refine Cong.sum fun j hj ↦ ?_
    have hj' := mem_range.mp hj
    have hU : Cong p 1 (harmonic 1 j) (∑ i ∈ range (j+1), (i : ℚ)^(p-2)) := by
      unfold harmonic
      rw [sum_range_succ', Nat.cast_zero, zero_pow (by omega : p - 2 ≠ 0), add_zero]
      refine Cong.sum fun i hi ↦ ?_
      have hi' := mem_range.mp hi
      simpa only [show p-1-1=p-2 by omega] using
        fermat_inverse_power (p := p) (a := i+1) (s := 1) (by omega) (by omega) (by omega)
    have hV := fermat_inverse_power (p := p) (a := j+1) (s := 2) (by omega) (by omega) (by omega)
    have hUI : (∑ i ∈ range (j+1), (i : ℚ)^(p-2)) ∈ R :=
      R.sum_mem (fun i _ ↦ R.pow_mem (integralRat_nat i) _)
    have hVI := reciprocal_pow_integral (p := p) (a := j+1) (by omega) (by omega) 2
    simpa only [mul_one_div, show p-1-2=p-3 by omega] using hU.mul hV hUI hVI
  have hreorder : (∑ j ∈ range (p-1), (∑ i ∈ range (j+1), (i : ℚ)^(p-2)) * (((j+1 : ℕ) : ℚ)^(p-3))) =
      ∑ k ∈ range (p-1), c k * (∑ j ∈ range (p-1), (((j+1 : ℕ) : ℚ)^(e k))) := by
    calc
      _ = ∑ j ∈ range (p-1), ∑ k ∈ range (p-1), c k * (((j+1 : ℕ) : ℚ)^(e k)) := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [sum_range_pow, show p-2+1=p-1 by omega, sum_mul]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [show ((p-2 : ℕ) : ℚ)+1 = ((p-1 : ℕ) : ℚ) by exact_mod_cast (show p-2+1=p-1 by omega)]
        simp only [e, c, pow_add, Nat.cast_add, Nat.cast_one]
        ring
      _ = _ := by rw [sum_comm]; simp only [mul_sum]
  rw [hreorder] at hfirst
  have hpi := integralRat_inv_of_lt (p := p) (a := p-1) (by omega) (by omega)
  have hci (k : ℕ) (hk : k < p-1) : c k ∈ R := by
    exact R.mul_mem (R.mul_mem (bernoulli_integral (by omega)) (integralRat_nat _)) hpi
  have hs : Cong p 1 (∑ k ∈ range (p-1), c k * (∑ j ∈ range (p-1), (((j+1 : ℕ) : ℚ)^(e k))))
    (∑ k ∈ range (p-1), if k = p-3 then -c k else 0) := by
    refine Cong.sum fun k hk ↦ ?_
    have hkr := mem_range.mp hk
    have hh := (prime_weight_three_power_sum h5 hkr).mul_left (hci k hkr)
    simpa only [mul_ite, mul_neg_one, mul_zero, e] using hh
  have hin : p-3 ∈ range (p-1) := mem_range.mpr (by omega)
  rw [sum_ite_eq', if_pos hin] at hs
  have hsigned : (-1 : ℚ)^(p-3) = 1 := by
    rw [show p-3=2*(m-1) by omega, pow_mul]
    norm_num
  have hcp := choose_prime_sub_one (p := p) (k := p-3) (by omega)
  rw [hsigned] at hcp
  have hB : B ∈ R := bernoulli_integral (by omega)
  have hInv := inverse_reflect_mod (p := p) (a := 1) (by omega) (by omega)
  have hInv' : Cong p 1 (1 / ((p-1 : ℕ) : ℚ)) (-1) := by simpa only [Nat.cast_one, div_one] using hInv
  have hc : Cong p 1 (c (p-3)) (-B) := by
    convert ((hcp.mul_left hB).mul hInv' (R.mul_mem hB R.one_mem)
      (by simpa only [one_div] using hpi)) using 1 <;> dsimp only [B, c] <;> ring
  exact hfirst.trans (hs.trans (by simpa only [neg_neg] using hc.neg))


/-! Ordered pairs and triples of indices in a finite sum. -/

private def orderedDouble (f g : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ range n, (∑ i ∈ range j, f i) * g j

private def orderedTriple (f g h : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ range n, orderedDouble f g k * h k

private lemma orderedDouble_succ (f g : ℕ → ℚ) (n : ℕ) :
    orderedDouble f g (n + 1) = orderedDouble f g n + (∑ i ∈ range n, f i) * g n :=
  sum_range_succ _ _

private lemma orderedTriple_succ (f g h : ℕ → ℚ) (n : ℕ) :
    orderedTriple f g h (n + 1) = orderedTriple f g h n + orderedDouble f g n * h n :=
  sum_range_succ _ _

private lemma orderedDouble_stuffle (f g : ℕ → ℚ) (n : ℕ) :
    (∑ i ∈ range n, f i) * (∑ i ∈ range n, g i) =
      orderedDouble f g n + orderedDouble g f n + ∑ i ∈ range n, f i * g i := by
  induction n with
  | zero => simp [orderedDouble]
  | succ n ih =>
    simp only [orderedDouble_succ, sum_range_succ]
    linear_combination ih

private lemma orderedTriple_insert (f g : ℕ → ℚ) (n : ℕ) :
    (∑ i ∈ range n, f i) * orderedDouble f g n =
      2 * orderedTriple f f g n + orderedTriple f g f n +
        orderedDouble (fun i ↦ f i ^ 2) g n + orderedDouble f (fun i ↦ f i * g i) n := by
  induction n with
  | zero => simp [orderedDouble, orderedTriple]
  | succ n ih =>
    simp only [orderedDouble_succ, orderedTriple_succ, sum_range_succ]
    have hs := orderedDouble_stuffle f f n
    simp only [← pow_two] at hs
    linear_combination ih + (g n) * hs

private lemma orderedTriple_cube (f : ℕ → ℚ) (n : ℕ) :
    6 * orderedTriple f f f n = (∑ i ∈ range n, f i)^3 -
      3 * (∑ i ∈ range n, f i) * (∑ i ∈ range n, f i^2) +
        2 * ∑ i ∈ range n, f i^3 := by
  induction n with
  | zero => simp [orderedDouble, orderedTriple]
  | succ n ih =>
    simp only [orderedTriple_succ, sum_range_succ]
    have hs := orderedDouble_stuffle f f n
    simp only [← pow_two] at hs
    linear_combination ih - 3 * (f n) * hs

private lemma orderedDouble_split (f g : ℕ → ℚ) (n m : ℕ) :
    orderedDouble f g (n + m) = orderedDouble f g n +
      orderedDouble (fun i ↦ f (n + i)) (fun i ↦ g (n + i)) m +
        (∑ i ∈ range n, f i) * ∑ i ∈ range m, g (n + i) := by
  unfold orderedDouble
  rw [sum_range_add, add_assoc, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_range_add, add_mul, add_comm]

private lemma swap_strict_triangular {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) (n : ℕ) :
    (∑ j ∈ range n, ∑ i ∈ range j, f i j) =
      ∑ i ∈ range n, ∑ j ∈ Ico (i+1) n, f i j := by
  classical
  calc
    _ = ∑ j ∈ range n, ∑ i ∈ range n, (if i < j then f i j else 0) := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hcut := sum_subset (range_mono (mem_range.mp hj).le)
          (f := fun i ↦ if i < j then f i j else 0) (fun i _ hi ↦ if_neg (by simpa only [mem_range] using hi))
      exact (sum_congr rfl (fun i hi ↦ (if_pos (mem_range.mp hi)).symm)).trans hcut
    _ = ∑ i ∈ range n, ∑ j ∈ range n, (if i < j then f i j else 0) := sum_comm
    _ = _ := by
      refine sum_congr rfl fun i _ ↦ ?_
      symm
      have hcut := sum_subset (fun j (hj : j ∈ Ico (i+1) n) ↦ mem_range.mpr (mem_Ico.mp hj).2)
          (f := fun j ↦ if i < j then f i j else 0) (fun j hj hi ↦ by
            have hn : ¬i < j := fun h ↦ hi (mem_Ico.mpr ⟨h, mem_range.mp hj⟩)
            exact if_neg hn)
      exact (sum_congr rfl (fun j hj ↦ (if_pos (mem_Ico.mp hj).1).symm)).trans hcut

private lemma orderedDouble_by_first (f g : ℕ → ℚ) (n : ℕ) :
    orderedDouble f g n = ∑ i ∈ range n, f i * ∑ j ∈ Ico (i + 1) n, g j := by
  simp only [orderedDouble, sum_mul, mul_sum]
  exact swap_strict_triangular _ _

private lemma orderedTriple_by_middle (f g h : ℕ → ℚ) (n : ℕ) :
    orderedTriple f g h n =
      ∑ j ∈ range n, (∑ i ∈ range j, f i) * g j * ∑ k ∈ Ico (j + 1) n, h k := by
  simp only [orderedTriple, orderedDouble, sum_mul, mul_sum]
  exact swap_strict_triangular _ _

private lemma orderedDouble_reflect (f g : ℕ → ℚ) (n : ℕ) :
    orderedDouble f g n =
      orderedDouble (fun i ↦ g (n - 1 - i)) (fun i ↦ f (n - 1 - i)) n := by
  by_cases hn : n = 0
  · simp [hn, orderedDouble]
  rw [orderedDouble_by_first f g, ← sum_range_reflect (fun i ↦ f i * ∑ j ∈ Ico (i+1) n, g j) n]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  have he := sum_Ico_reflect g 0 (m := i) (n := n-1) (by omega)
  simp only [Nat.Ico_zero_eq_range, Nat.sub_add_cancel (show 1 ≤ n by omega), Nat.sub_zero] at he
  rw [show n - 1 - i + 1 = n - i by omega, ← he]
  ring

private lemma orderedTriple_reflect (f g h : ℕ → ℚ) (n : ℕ) :
    orderedTriple f g h n = orderedTriple
      (fun i ↦ h (n - 1 - i)) (fun i ↦ g (n - 1 - i)) (fun i ↦ f (n - 1 - i)) n := by
  by_cases hn : n = 0
  · simp [hn, orderedTriple]
  rw [orderedTriple_by_middle, orderedTriple_by_middle, ← sum_range_reflect
    (fun j ↦ (∑ i ∈ range j, f i) * g j * ∑ k ∈ Ico (j+1) n, h k) n]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' := mem_range.mp hj
  have hTail := sum_Ico_reflect h 0 (m := j) (n := n-1) (by omega)
  have hHead := sum_Ico_reflect f (j+1) (m := n) (n := n-1) (by omega)
  simp only [Nat.Ico_zero_eq_range, Nat.sub_add_cancel (show 1 ≤ n by omega),
    Nat.sub_self, Nat.sub_zero] at hTail hHead
  rw [show n - (j+1) = n - 1 - j by omega] at hHead
  rw [show n - 1 - j + 1 = n - j by omega]
  rw [← hTail, hHead]
  ring

private lemma sum_below_diagonal {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) (n : ℕ) :
    (∑ j ∈ range n, ∑ i ∈ range (n - j), f i j) =
      ∑ k ∈ range n, ∑ i ∈ range (k + 1), f i (k - i) := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij (fun u _ ↦ ⟨u.2 + u.1, u.2⟩) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [mem_sigma, mem_range] at hu ⊢
    omega
  · rintro ⟨j,i⟩ ha ⟨j',i'⟩ hb he
    have hj : i+j = i'+j' := congrArg Sigma.fst he
    have hi : i = i' := congrArg (fun t : Sigma (fun _ : ℕ ↦ ℕ) ↦ t.2) he
    have hj' : j = j' := by omega
    subst j'
    subst i'
    rfl
  · rintro ⟨k,i⟩ hi
    simp only [mem_sigma, mem_range] at hi
    refine ⟨⟨k-i,i⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_range]
      omega
    · simp only [Nat.add_sub_of_le (show i ≤ k by omega)]
  · rintro ⟨j,i⟩ hi
    simp only [Nat.add_sub_cancel_left]

private lemma Cong.orderedDouble {p r n : ℕ} [Fact p.Prime] {f f' g g' : ℕ → ℚ}
    (hf : ∀ i < n, Cong p r (f i) (f' i)) (hg : ∀ i < n, Cong p r (g i) (g' i))
    (hf' : ∀ i < n, f' i ∈ integralRat p) (hgI : ∀ i < n, g i ∈ integralRat p) :
    Cong p r (orderedDouble f g n) (orderedDouble f' g' n) := by
  have houter (j : ℕ) (hj : j ∈ range n) := mem_range.mp hj
  refine Cong.sum fun j hj ↦ ?_
  refine (Cong.sum fun i hi ↦ hf i ((mem_range.mp hi).trans (houter j hj))).mul (hg j (houter j hj)) ?_ (hgI j (houter j hj))
  exact (integralRat p).sum_mem fun i hi ↦ hf' i ((mem_range.mp hi).trans (houter j hj))

private lemma Cong.orderedTriple {p r n : ℕ} [Fact p.Prime] {f f' g g' h h' : ℕ → ℚ}
    (hf : ∀ i < n, Cong p r (f i) (f' i)) (hg : ∀ i < n, Cong p r (g i) (g' i)) (hh : ∀ i < n, Cong p r (h i) (h' i))
    (hf' : ∀ i < n, f' i ∈ integralRat p) (hg' : ∀ i < n, g' i ∈ integralRat p)
    (hgI : ∀ i < n, g i ∈ integralRat p) (hhI : ∀ i < n, h i ∈ integralRat p) :
    Cong p r (orderedTriple f g h n) (orderedTriple f' g' h' n) := by
  refine Cong.sum fun k hk ↦ ?_
  have hkn := mem_range.mp hk
  have hkf := Cong.orderedDouble (n := k) (fun i hi ↦ hf i (hi.trans hkn)) (fun i hi ↦ hg i (hi.trans hkn))
    (fun i hi ↦ hf' i (hi.trans hkn)) (fun i hi ↦ hgI i (hi.trans hkn))
  refine hkf.mul (hh k hkn) ?_ (hhI k hkn)
  exact (integralRat p).sum_mem (fun j hj ↦
    (integralRat p).mul_mem ((integralRat p).sum_mem fun i hi ↦ hf' i ((mem_range.mp hi).trans ((mem_range.mp hj).trans hkn)))
      (hg' j ((mem_range.mp hj).trans hkn)))


private def inverseWeight (s i : ℕ) : ℚ := 1 / ((i + 1 : ℕ) : ℚ)^s

private def orderedHarmonic (s t n : ℕ) : ℚ :=
  orderedDouble (inverseWeight s) (inverseWeight t) n

private lemma inverse_weight_mul (s t i : ℕ) :
    inverseWeight s i * inverseWeight t i = inverseWeight (s+t) i := by
  simp only [inverseWeight, div_mul_div_comm, one_mul, pow_add]

private lemma ordered_harmonic_stuffle (s t n : ℕ) :
    harmonic s n * harmonic t n =
      orderedHarmonic s t n + orderedHarmonic t s n + harmonic (s+t) n := by
  have h := orderedDouble_stuffle (inverseWeight s) (inverseWeight t) n
  simp only [inverse_weight_mul] at h
  exact h

private lemma inverse_residue_reflect {p a : ℕ} [Fact p.Prime] (s : ℕ)
    (ha : 0 < a) (hap : a < p) :
    Cong p 1 (1 / (((p-a : ℕ) : ℚ)^s)) ((-1 : ℚ)^s * (1 / (a : ℚ)^s)) := by
  have hI : -(1 / (a : ℚ)) ∈ integralRat p := by
    simpa only [pow_one] using (integralRat p).neg_mem (reciprocal_pow_integral ha hap 1)
  have h := (inverse_reflect_mod ha hap).pow hI s
  rw [show -(1 / (a : ℚ)) = (-1 : ℚ) * (1 / (a : ℚ)) by ring, mul_pow] at h
  simpa only [div_pow, one_pow] using h

private lemma reciprocal_squares_half_mod {p m : ℕ} [Fact p.Prime] (hp : p = 2*m+1) (h5 : 5 ≤ p) :
    Cong p 1 (harmonic 2 m) 0 := by
  let R := integralRat p
  have h₃ := integralRat_inv_of_lt (p := p) (a := 3) (by omega) (by omega)
  have hI : 7/3*bernoulli (p-3) ∈ R :=
    R.mul_mem (R.mul_mem (integralRat_nat 7) h₃) (bernoulli_integral (by omega))
  refine ((reciprocal_squares_half hp h5).descend (by omega)).trans ?_
  convert Cong.prime_multiple (n := 1) hI using 1 <;> simp only [pow_one] <;> ring

private lemma reciprocal_squares_full_mod {p m : ℕ} [Fact p.Prime] (hp : p = 2*m+1) (h5 : 5 ≤ p) :
    Cong p 1 (harmonic 2 (p-1)) 0 := by
  let R := integralRat p
  have h₃ := integralRat_inv_of_lt (p := p) (a := 3) (by omega) (by omega)
  have hI : 2/3*bernoulli (p-3) ∈ R :=
    R.mul_mem (R.mul_mem (integralRat_nat 2) h₃) (bernoulli_integral (by omega))
  refine ((reciprocal_squares_full hp h5).descend (by omega)).trans ?_
  convert Cong.prime_multiple (n := 1) hI using 1 <;> simp only [pow_one] <;> ring

private lemma harmonic_half_one_two {p m : ℕ} [Fact p.Prime] (hp : p = 2*m+1) (h5 : 5 ≤ p) :
    Cong p 1 (orderedHarmonic 1 2 m) (3/2 * bernoulli (p-3)) ∧
    Cong p 1 (orderedHarmonic 2 1 m) (bernoulli (p-3)/2) := by
  let R := integralRat p
  let B := bernoulli (p-3)
  have hfull : Cong p 1 (orderedHarmonic 1 2 (m+m)) B := by
    simpa only [show p-1=m+m by omega, orderedHarmonic, orderedDouble, inverseWeight, harmonic,
      mul_one_div] using harmonic_full_one_two hp h5
  rw [orderedHarmonic, orderedDouble_split] at hfull
  have hupper : Cong p 1
      (orderedDouble (fun i ↦ inverseWeight 1 (m+i)) (fun i ↦ inverseWeight 2 (m+i)) m)
      (-orderedHarmonic 2 1 m) := by
    rw [orderedDouble_reflect]
    have h₂ (i : ℕ) (hi : i < m) :
        Cong p 1 (inverseWeight 2 (m + (m-1-i))) (inverseWeight 2 i) := by
      simpa only [inverseWeight, show m+(m-1-i)+1 = p-(i+1) by omega,
        show (-1 : ℚ)^2 = 1 by norm_num, one_mul] using
        inverse_residue_reflect (p := p) (a := i+1) 2 (by omega) (by omega)
    have h₁ (i : ℕ) (hi : i < m) :
        Cong p 1 (inverseWeight 1 (m + (m-1-i))) (-inverseWeight 1 i) := by
      simpa only [inverseWeight, show m+(m-1-i)+1 = p-(i+1) by omega, pow_one, neg_one_mul] using
        inverse_residue_reflect (p := p) (a := i+1) 1 (by omega) (by omega)
    have hh := Cong.orderedDouble h₂ h₁
      (fun i hi ↦ reciprocal_pow_integral (by omega : 0 < i+1) (by omega) 2)
      (fun i hi ↦ reciprocal_pow_integral (by omega : 0 < m+(m-1-i)+1) (by omega) 1)
    simpa only [orderedDouble, orderedHarmonic, mul_neg, sum_neg_distrib] using hh
  have hsum : Cong p 1 (upperHarmonic 2 m) (harmonic 2 m) := by
    rw [upper_harmonic_reflect hp]
    refine Cong.sum fun i hi ↦ ?_
    have hi' := mem_range.mp hi
    simpa only [show (-1 : ℚ)^2 = 1 by norm_num, one_mul] using
      inverse_residue_reflect (p := p) (a := i+1) 2 (by omega) (by omega)
  have hG := (hsum.trans (reciprocal_squares_half_mod hp h5)).mul_left (harmonic_integral (p := p) (n := m) (by omega) 1)
  have hcross : Cong p 1 ((∑ i ∈ range m, inverseWeight 1 i) * ∑ i ∈ range m, inverseWeight 2 (m+i)) 0 := by
    simpa only [mul_zero, harmonic, upperHarmonic, inverseWeight] using hG
  have hdiff := (((Cong.refl (orderedHarmonic 1 2 m)).add hupper).add hcross).symm.trans hfull
  have hdiff' : Cong p 1 (orderedHarmonic 1 2 m - orderedHarmonic 2 1 m) B :=
    by simpa only [add_zero, sub_eq_add_neg] using hdiff
  have hprod := (reciprocal_squares_half_mod hp h5).mul_left (harmonic_integral (p := p) (n := m) (by omega) 1)
  rw [ordered_harmonic_stuffle, mul_zero] at hprod
  have hpair : Cong p 1 (orderedHarmonic 1 2 m + orderedHarmonic 2 1 m) (2*B) := by
    convert hprod.sub (reciprocal_cubes_half hp h5) using 1 <;> (try dsimp only [B]) <;> ring
  have ht := integralRat_inv_of_lt (p := p) (a := 2) (by omega) (by omega)
  constructor
  · convert (hpair.add hdiff').mul_div ht using 1 <;> (try dsimp only [B]) <;> ring
  · convert (hpair.sub hdiff').mul_div ht using 1 <;> (try dsimp only [B]) <;> ring

private def evenWeight (s i : ℕ) : ℚ := if i % 2 = 1 then inverseWeight s i else 0

private def oddWeight (s i : ℕ) : ℚ := if i % 2 = 0 then inverseWeight s i else 0

private lemma inverse_weight_split (s i : ℕ) : evenWeight s i + oddWeight s i = inverseWeight s i := by
  by_cases hi : i % 2 = 0
  · simp [evenWeight, oddWeight, hi]
  · have hi' : i % 2 = 1 := by omega
    simp [evenWeight, oddWeight, hi']

private lemma even_weight_even (s i : ℕ) : evenWeight s (2*i) = 0 := by
  rw [evenWeight, if_neg (by omega)]

private lemma odd_weight_odd (s i : ℕ) : oddWeight s (2*i+1) = 0 := by
  rw [oddWeight, if_neg (by omega)]

private lemma even_weight_odd (s i : ℕ) : evenWeight s (2*i+1) = inverseWeight s i / 2^s := by
  rw [evenWeight, if_pos (by omega)]
  simp only [inverseWeight, show 2*i+1+1=2*(i+1) by omega, Nat.cast_mul, Nat.cast_ofNat, mul_pow, div_div]
  rw [mul_comm ((2 : ℚ)^s)]

private lemma odd_weight_even (s i : ℕ) : oddWeight s (2*i) = inverseWeight s (2*i) := by
  rw [oddWeight, if_pos (by omega)]

private lemma even_weight_sum (s m : ℕ) : (∑ i ∈ range (2*m), evenWeight s i) = harmonic s m / 2^s := by
  induction m with
  | zero => simp [harmonic]
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      even_weight_even, even_weight_odd, harmonic_succ]
    unfold inverseWeight
    ring

private lemma even_weight_sum_next (s m : ℕ) :
    (∑ i ∈ range (2*m+1), evenWeight s i) = harmonic s m / 2^s := by
  rw [sum_range_succ, even_weight_even, add_zero, even_weight_sum]

private lemma sum_pairs (f : ℕ → ℚ) (m : ℕ) :
    (∑ i ∈ range (2*m), f i) = ∑ i ∈ range m, (f (2*i) + f (2*i+1)) := by
  have h := sum_residue_pairs (fun a ↦ f (a-1)) m
  simp only [Nat.add_sub_cancel] at h
  rw [h]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [show 2*(i+1)-1=2*i+1 by omega]
  exact add_comm _ _

private lemma even_weight_pair (s t m : ℕ) :
    orderedDouble (evenWeight s) (evenWeight t) (2*m) = orderedHarmonic s t m / 2^(s+t) := by
  unfold orderedHarmonic orderedDouble
  rw [sum_pairs, sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [even_weight_even, mul_zero, zero_add, even_weight_odd, even_weight_sum_next, pow_add]
  exact div_mul_div_comm _ _ _ _


private lemma even_weight_integral {p i : ℕ} [Fact p.Prime] (hi : i+1 < p) (s : ℕ) :
    evenWeight s i ∈ integralRat p := by
  unfold evenWeight
  split_ifs
  · exact reciprocal_pow_integral (by omega) hi s
  · exact (integralRat p).zero_mem

private lemma odd_weight_integral {p i : ℕ} [Fact p.Prime] (hi : i+1 < p) (s : ℕ) :
    oddWeight s i ∈ integralRat p := by
  unfold oddWeight
  split_ifs
  · exact reciprocal_pow_integral (by omega) hi s
  · exact (integralRat p).zero_mem

private lemma even_weight_reflect {p m i : ℕ} [Fact p.Prime] (hp : p = 2*m+1)
    (hi : i < 2*m) (s : ℕ) :
    Cong p 1 (evenWeight s (2*m-1-i)) ((-1 : ℚ)^s * oddWeight s i) := by
  unfold evenWeight oddWeight
  by_cases h : i % 2 = 0
  · rw [if_pos (by omega), if_pos h]
    simpa only [inverseWeight, show 2*m-1-i+1=p-(i+1) by omega] using
      inverse_residue_reflect (p := p) (a := i+1) s (by omega) (by omega)
  · rw [if_neg (by omega), if_neg h, mul_zero]
    exact Cong.refl _

private lemma odd_weight_reflect {p m i : ℕ} [Fact p.Prime] (hp : p = 2*m+1)
    (hi : i < 2*m) (s : ℕ) :
    Cong p 1 (oddWeight s (2*m-1-i)) ((-1 : ℚ)^s * evenWeight s i) := by
  unfold evenWeight oddWeight
  by_cases h : i % 2 = 1
  · rw [if_pos (by omega), if_pos h]
    simpa only [inverseWeight, show 2*m-1-i+1=p-(i+1) by omega] using
      inverse_residue_reflect (p := p) (a := i+1) s (by omega) (by omega)
  · rw [if_neg (by omega), if_neg h, mul_zero]
    exact Cong.refl _

private lemma even_odd_weight_disjoint (s t i : ℕ) : evenWeight s i * oddWeight t i = 0 := by
  unfold evenWeight oddWeight
  by_cases h : i%2=0
  · rw [if_neg (by omega), zero_mul]
  · rw [if_neg h, mul_zero]

private lemma odd_weight_mul (s t i : ℕ) : oddWeight s i * oddWeight t i = oddWeight (s+t) i := by
  unfold oddWeight
  split_ifs
  · exact inverse_weight_mul s t i
  · rw [zero_mul]

private lemma parity_single_sums {p m : ℕ} [Fact p.Prime] (hp : p = 2*m+1) (h5 : 5 ≤ p) :
    let E (s : ℕ) := ∑ i ∈ range (2*m), evenWeight s i
    let O (s : ℕ) := ∑ i ∈ range (2*m), oddWeight s i
    let B := bernoulli (p-3)
    let q := fermatQuotient p
    Cong p 1 (E 1) (-q) ∧ Cong p 1 (E 2) 0 ∧ Cong p 1 (E 3) (-B/4) ∧
      Cong p 1 (O 1) q ∧ Cong p 1 (O 2) 0 ∧ Cong p 1 (O 3) (B/4) := by
  dsimp only
  let R := integralRat p
  let B := bernoulli (p-3)
  let q := fermatQuotient p
  have h₂ := integralRat_inv_of_lt (p := p) (a := 2) (by omega) (by omega)
  have h₈ (s : ℕ) : ((2 : ℚ)^s)⁻¹ ∈ R := by rw [← inv_pow]; exact R.pow_mem h₂ s
  have hE₁ : Cong p 1 (∑ i ∈ range (2*m), evenWeight 1 i) (-q) := by
    rw [even_weight_sum]
    convert (reciprocal_sum_half_mod hp h5).mul_div (h₈ 1) using 1 <;> dsimp [q] <;> ring
  have hE₂ : Cong p 1 (∑ i ∈ range (2*m), evenWeight 2 i) 0 := by
    rw [even_weight_sum]
    simpa only [zero_div] using (reciprocal_squares_half_mod hp h5).mul_div (h₈ 2)
  have hE₃ : Cong p 1 (∑ i ∈ range (2*m), evenWeight 3 i) (-B/4) := by
    rw [even_weight_sum]
    convert (reciprocal_cubes_half hp h5).mul_div (h₈ 3) using 1 <;> dsimp [B] <;> ring
  have hO (s : ℕ) : Cong p 1 (∑ i ∈ range (2*m), oddWeight s i) ((-1 : ℚ)^s * ∑ i ∈ range (2*m), evenWeight s i) := by
    rw [← sum_range_reflect (oddWeight s), mul_sum]
    exact Cong.sum (fun i hi ↦ odd_weight_reflect hp (mem_range.mp hi) s)
  have hO₁ : Cong p 1 (∑ i ∈ range (2*m), oddWeight 1 i) q :=
    (by simpa only [pow_one, neg_one_mul] using hO 1 : Cong p 1 _ _).trans
      (by simpa only [neg_neg] using hE₁.neg)
  have hO₂ : Cong p 1 (∑ i ∈ range (2*m), oddWeight 2 i) 0 := by
    have h := hO 2
    norm_num at h
    exact h.trans hE₂
  have hO₃ : Cong p 1 (∑ i ∈ range (2*m), oddWeight 3 i) (B/4) := by
    have h := hO 3
    norm_num at h
    apply h.trans
    simpa only [neg_div, neg_neg] using hE₃.neg
  exact ⟨hE₁, hE₂, hE₃, hO₁, hO₂, hO₃⟩

private lemma ordered_double_scalars (a b : ℚ) (f g : ℕ → ℚ) (n : ℕ) :
    orderedDouble (fun i ↦ a * f i) (fun i ↦ b * g i) n = (a*b) * orderedDouble f g n := by
  unfold orderedDouble
  conv_rhs => rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← mul_sum]
  ring

private lemma odd_pair_reflect {p m : ℕ} [Fact p.Prime] (hp : p = 2*m+1) (s t : ℕ) :
    Cong p 1 (orderedDouble (oddWeight s) (oddWeight t) (2*m))
      ((-1 : ℚ)^(s+t) * orderedDouble (evenWeight t) (evenWeight s) (2*m)) := by
  rw [orderedDouble_reflect (oddWeight s) (oddWeight t)]
  have h := Cong.orderedDouble (fun _ hi ↦ odd_weight_reflect hp hi t) (fun _ hi ↦ odd_weight_reflect hp hi s)
    (fun i hi ↦ (integralRat p).mul_mem ((integralRat p).pow_mem ((integralRat p).neg_mem (integralRat p).one_mem) t)
      (even_weight_integral (by omega) t))
    (fun i hi ↦ odd_weight_integral (by omega : (2*m-1-i)+1 < p) s)
  rw [ordered_double_scalars, ← pow_add, Nat.add_comm t s] at h
  exact h

private lemma mixed_pair_reflect {p m : ℕ} [Fact p.Prime] (hp : p = 2*m+1) (s t : ℕ) :
    Cong p 1 (orderedDouble (evenWeight s) (oddWeight t) (2*m))
      ((-1 : ℚ)^(s+t) * orderedDouble (evenWeight t) (oddWeight s) (2*m)) := by
  rw [orderedDouble_reflect (evenWeight s) (oddWeight t)]
  have h := Cong.orderedDouble (fun _ hi ↦ odd_weight_reflect hp hi t) (fun _ hi ↦ even_weight_reflect hp hi s)
    (fun i hi ↦ (integralRat p).mul_mem ((integralRat p).pow_mem ((integralRat p).neg_mem (integralRat p).one_mem) t)
      (even_weight_integral (by omega) t))
    (fun i hi ↦ even_weight_integral (by omega : (2*m-1-i)+1 < p) s)
  rw [ordered_double_scalars, ← pow_add, Nat.add_comm t s] at h
  exact h

private lemma ordered_harmonic_by_parity (s t m : ℕ) :
    orderedHarmonic s t (2*m) = orderedDouble (evenWeight s) (evenWeight t) (2*m) +
      orderedDouble (evenWeight s) (oddWeight t) (2*m) +
      orderedDouble (oddWeight s) (evenWeight t) (2*m) +
      orderedDouble (oddWeight s) (oddWeight t) (2*m) := by
  have hsum (u j : ℕ) : (∑ i ∈ range j, inverseWeight u i) =
      (∑ i ∈ range j, evenWeight u i) + ∑ i ∈ range j, oddWeight u i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ (inverse_weight_split u i).symm
  unfold orderedHarmonic orderedDouble
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [hsum, ← inverse_weight_split t j]
  ring

private lemma parity_weight_three_pairs {p m : ℕ} [Fact p.Prime] (hp : p = 2*m+1) (h5 : 5 ≤ p) :
    let E := evenWeight
    let O := oddWeight
    let B := bernoulli (p-3)
    Cong p 1 (orderedDouble (E 1) (E 2) (2*m)) (3*B/16) ∧
      Cong p 1 (orderedDouble (E 2) (E 1) (2*m)) (B/16) ∧
      Cong p 1 (orderedDouble (O 1) (O 2) (2*m)) (-B/16) ∧
      Cong p 1 (orderedDouble (O 2) (O 1) (2*m)) (-3*B/16) ∧
      Cong p 1 (orderedDouble (E 1) (O 2) (2*m)) (7*B/16) ∧
      Cong p 1 (orderedDouble (E 2) (O 1) (2*m)) (-7*B/16) := by
  dsimp only
  let R := integralRat p
  let B := bernoulli (p-3)
  have h₂ := integralRat_inv_of_lt (p := p) (a := 2) (by omega) (by omega)
  have h₈ : (8 : ℚ)⁻¹ ∈ R := by convert R.pow_mem h₂ 3 using 1 <;> norm_num
  have hh := harmonic_half_one_two hp h5
  have hE₁₂ : Cong p 1 (orderedDouble (evenWeight 1) (evenWeight 2) (2*m)) (3*B/16) := by
    rw [even_weight_pair]
    convert hh.1.mul_div h₈ using 1 <;> (try dsimp only [B]) <;> norm_num <;> ring
  have hE₂₁ : Cong p 1 (orderedDouble (evenWeight 2) (evenWeight 1) (2*m)) (B/16) := by
    rw [even_weight_pair]
    convert hh.2.mul_div h₈ using 1 <;> (try dsimp only [B]) <;> norm_num <;> ring
  have hO₁₂ : Cong p 1 (orderedDouble (oddWeight 1) (oddWeight 2) (2*m)) (-B/16) := by
    have h := odd_pair_reflect hp 1 2
    norm_num at h
    exact h.trans (by simpa only [neg_div] using hE₂₁.neg)
  have hO₂₁ : Cong p 1 (orderedDouble (oddWeight 2) (oddWeight 1) (2*m)) (-3*B/16) := by
    have h := odd_pair_reflect hp 2 1
    norm_num at h
    convert h.trans hE₁₂.neg using 1 <;> ring
  let X := orderedDouble (evenWeight 1) (oddWeight 2) (2*m)
  let Y := orderedDouble (evenWeight 2) (oddWeight 1) (2*m)
  let Z := orderedDouble (oddWeight 1) (evenWeight 2) (2*m)
  have hAll : Cong p 1 (orderedHarmonic 1 2 (2*m)) B := by
    simpa only [show p-1=2*m by omega, orderedHarmonic, orderedDouble, inverseWeight, harmonic,
      mul_one_div] using harmonic_full_one_two hp h5
  rw [ordered_harmonic_by_parity] at hAll
  have hXZ : Cong p 1 (X + Z) (7*B/8) := by
    convert (hAll.sub hE₁₂).sub hO₁₂ using 1 <;> (try dsimp only [X,Z]) <;> ring
  have hE₂ := (parity_single_sums hp h5).2.1
  have hOI : (∑ i ∈ range (2*m), oddWeight 1 i) ∈ R :=
    R.sum_mem fun i hi ↦ odd_weight_integral (by have := mem_range.mp hi; omega) 1
  have hCross := hE₂.mul_right hOI
  rw [orderedDouble_stuffle, zero_mul] at hCross
  have hYZ : Cong p 1 (Y+Z) 0 := by
    simpa only [even_odd_weight_disjoint, sum_const_zero, add_zero, Y, Z] using hCross
  have hZ : Cong p 1 Z (-Y) := by
    convert hYZ.sub (Cong.refl Y) using 1 <;> ring
  have hXY : Cong p 1 X (-Y) := by
    have h := mixed_pair_reflect hp 1 2
    norm_num at h
    exact h
  have hXX : Cong p 1 (X+X) (7*B/8) := ((Cong.refl X).add (hZ.trans hXY.symm)).symm.trans hXZ
  have hX : Cong p 1 X (7*B/16) := by convert hXX.mul_div h₂ using 1 <;> ring
  have hY : Cong p 1 Y (-7*B/16) := by
    convert (hXY.symm.trans hX).neg using 1 <;> ring
  exact ⟨hE₁₂, hE₂₁, hO₁₂, hO₂₁, hX, hY⟩


private lemma inverse_pair_split (a b : ℕ) :
    inverseWeight 1 a * inverseWeight 1 b =
      inverseWeight 1 (a + b + 1) * (inverseWeight 1 a + inverseWeight 1 b) := by
  simp only [inverseWeight, pow_one, Nat.cast_add, Nat.cast_one]
  have ha : (a : ℚ)+1 ≠ 0 := by positivity
  have hb : (b : ℚ)+1 ≠ 0 := by positivity
  have hab : (a : ℚ)+(b : ℚ)+1+1 ≠ 0 := by positivity
  field_simp [ha,hb,hab]
  <;> ring

private lemma harmonic_antidiagonal (n : ℕ) :
    (∑ j ∈ range n, inverseWeight 1 j * inverseWeight 1 (n-1-j)) =
      2 * inverseWeight 1 n * harmonic 1 n := by
  calc
    _ = ∑ j ∈ range n, inverseWeight 1 n * (inverseWeight 1 j + inverseWeight 1 (n-1-j)) := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hj' := mem_range.mp hj
      rw [inverse_pair_split, show j+(n-1-j)+1 = n by omega]
    _ = _ := by
      rw [← mul_sum, sum_add_distrib, sum_range_reflect (inverseWeight 1)]
      change inverseWeight 1 n * (harmonic 1 n + harmonic 1 n) = _
      ring

private lemma harmonic_triangle_two (n : ℕ) :
    (∑ j ∈ range n, ∑ i ∈ range (n-j), inverseWeight 1 i * inverseWeight 1 j) =
      2 * orderedHarmonic 1 1 (n+1) := by
  rw [sum_below_diagonal, orderedHarmonic, orderedDouble, sum_range_succ']
  simp only [sum_range_zero, zero_mul, add_zero, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have h := harmonic_antidiagonal (k+1)
  rw [Nat.add_sub_cancel] at h
  convert h using 1 <;> change _ = 2 * inverseWeight 1 (k+1) * harmonic 1 (k+1) <;>
    change 2 * (harmonic 1 (k+1) * inverseWeight 1 (k+1)) = _ <;> ring

private lemma harmonic_triangle_two_prefix (n : ℕ) :
    (∑ j ∈ range n, harmonic 1 (n-1-j) * inverseWeight 1 j) =
      2 * orderedHarmonic 1 1 n := by
  cases n with
  | zero => simp [orderedHarmonic, orderedDouble]
  | succ n =>
    rw [Nat.succ_sub_one, sum_range_succ, Nat.sub_self, show harmonic 1 0 = 0 by simp [harmonic], zero_mul, add_zero]
    simp only [harmonic, sum_mul]
    exact harmonic_triangle_two n

private lemma harmonic_antidiagonal_prefix (n : ℕ) :
    (∑ j ∈ range n, harmonic 1 j * inverseWeight 1 j * inverseWeight 1 (n-1-j)) =
      3 * inverseWeight 1 n * orderedHarmonic 1 1 n := by
  have hs : (∑ j ∈ range n, harmonic 1 j * inverseWeight 1 (n-1-j)) =
      2 * orderedHarmonic 1 1 n := by
    rw [← sum_range_reflect (fun j ↦ harmonic 1 j * inverseWeight 1 (n-1-j)) n]
    exact (sum_congr rfl (fun j hj ↦ by
      rw [Nat.sub_sub_self (by have := mem_range.mp hj; omega : j ≤ n-1)])).trans (harmonic_triangle_two_prefix n)
  calc
    _ = inverseWeight 1 n * ((∑ j ∈ range n, harmonic 1 j * inverseWeight 1 j) +
          ∑ j ∈ range n, harmonic 1 j * inverseWeight 1 (n-1-j)) := by
      rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj' := mem_range.mp hj
      rw [mul_assoc, inverse_pair_split, show j+(n-1-j)+1=n by omega]
      ring
    _ = _ := by
      rw [hs]
      change inverseWeight 1 n * (orderedHarmonic 1 1 n + 2 * orderedHarmonic 1 1 n) = _
      ring

private lemma harmonic_triangle_three_prefix (n : ℕ) :
    (∑ j ∈ range n, orderedHarmonic 1 1 (n-1-j) * inverseWeight 1 j) =
      3 * orderedTriple (inverseWeight 1) (inverseWeight 1) (inverseWeight 1) n := by
  cases n with
  | zero => simp [orderedTriple]
  | succ n =>
    rw [Nat.succ_sub_one, sum_range_succ, Nat.sub_self,
      show orderedHarmonic 1 1 0 = 0 by simp [orderedHarmonic, orderedDouble], zero_mul, add_zero]
    have hh : (∑ j ∈ range n, orderedHarmonic 1 1 (n-j) * inverseWeight 1 j) =
        ∑ k ∈ range n, ∑ i ∈ range (k+1), harmonic 1 i * inverseWeight 1 i * inverseWeight 1 (k-i) := by
      change (∑ j ∈ range n, (∑ i ∈ range (n-j), harmonic 1 i * inverseWeight 1 i) * inverseWeight 1 j) = _
      simp only [sum_mul]
      exact sum_below_diagonal
        (fun i j ↦ harmonic 1 i * inverseWeight 1 i * inverseWeight 1 j) n
    rw [hh, orderedTriple, sum_range_succ']
    simp only [show orderedDouble (inverseWeight 1) (inverseWeight 1) 0 = 0 by simp [orderedDouble],
      zero_mul, add_zero, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    have h := harmonic_antidiagonal_prefix (k+1)
    rw [Nat.add_sub_cancel] at h
    rw [h]
    change 3 * inverseWeight 1 (k+1) * orderedHarmonic 1 1 (k+1) =
      3 * (orderedHarmonic 1 1 (k+1) * inverseWeight 1 (k+1))
    ring


private lemma inverse_weight_pow (s i : ℕ) : inverseWeight 1 i ^ s = inverseWeight s i := by
  simp only [inverseWeight, div_pow, pow_one, one_pow]

private lemma ordered_harmonic_integral {p n : ℕ} [Fact p.Prime] (hn : n < p) (s t : ℕ) :
    orderedHarmonic s t n ∈ integralRat p := by
  unfold orderedHarmonic orderedDouble
  refine (integralRat p).sum_mem fun j hj ↦ ?_
  have h := mem_range.mp hj
  exact (integralRat p).mul_mem (harmonic_integral (by omega) s) (reciprocal_pow_integral (by omega) (by omega) t)

private lemma harmonic_half_repeated {p m : ℕ} [Fact p.Prime] (hp : p = 2*m+1) (h5 : 5 ≤ p) :
    let q := fermatQuotient p
    let B := bernoulli (p-3)
    Cong p 1 (orderedHarmonic 1 1 m) (2*q^2) ∧
      Cong p 1 (orderedTriple (inverseWeight 1) (inverseWeight 1) (inverseWeight 1) m)
        (-4/3*q^3 - 2/3*B) := by
  dsimp only
  let R := integralRat p
  let q := fermatQuotient p
  let B := bernoulli (p-3)
  let H := harmonic 1 m
  let J := harmonic 2 m
  let K := harmonic 3 m
  let P := orderedHarmonic 1 1 m
  let T := orderedTriple (inverseWeight 1) (inverseWeight 1) (inverseWeight 1) m
  have h₂ := integralRat_inv_of_lt (p := p) (a := 2) (by omega) (by omega)
  have h₃ := integralRat_inv_of_lt (p := p) (a := 3) (by omega) (by omega)
  have h₆ : (6 : ℚ)⁻¹ ∈ R := by convert R.mul_mem h₂ h₃ using 1 <;> norm_num
  have hq := fermatQuotient_integral (p := p) (by omega)
  have hq₂ := R.mul_mem (R.neg_mem (integralRat_nat 2)) hq
  have h1 := reciprocal_sum_half_mod hp h5
  have h2 := reciprocal_squares_half_mod hp h5
  have h3 := reciprocal_cubes_half hp h5
  have hPE := ordered_harmonic_stuffle 1 1 m
  have hP : 2*P = H^2-J := by
    change H*H = P+P+J at hPE
    linear_combination -hPE
  have hT : 6*T = H^3-3*H*J+2*K := by
    have h := orderedTriple_cube (inverseWeight 1) m
    simp only [inverse_weight_pow] at h
    exact h
  have hP' := (h1.pow hq₂ 2).sub h2
  have hT' := ((h1.pow hq₂ 3).sub (h2.mul_left (R.mul_mem (integralRat_nat 3)
    (harmonic_integral (p := p) (n := m) (by omega) 1)))).add (h3.mul_left (integralRat_nat 2))
  constructor
  · have h : Cong p 1 (2*P) (4*q^2) := by
      rw [hP]
      convert hP' using 1 <;> (try dsimp only [H,J,q]) <;> ring
    convert h.mul_div h₂ using 1 <;> (try dsimp only [P,q]) <;> ring
  · have h : Cong p 1 (6*T) (-8*q^3-4*B) := by
      rw [hT]
      convert hT' using 1 <;> (try dsimp only [H,J,K,q,B]) <;> ring
    convert h.mul_div h₆ using 1 <;> (try dsimp only [T,q,B]) <;> ring

private lemma odd_reciprocal_weighted_reflect {p m : ℕ} [Fact p.Prime] (hp : p = 2*m+1)
    {f : ℕ → ℚ} (hf : ∀ k < m, f k ∈ integralRat p) :
    Cong p 1 (∑ k ∈ range m, f k * inverseWeight 1 (2*k))
      (-1/2 * ∑ k ∈ range m, f (m-1-k) * inverseWeight 1 k) := by
  rw [← sum_range_reflect (fun k ↦ f k * inverseWeight 1 (2*k)) m, mul_sum]
  refine Cong.sum fun k hk ↦ ?_
  have hk' := mem_range.mp hk
  have h := inverse_reflect_mod (p := p) (a := 2*(k+1)) (by omega) (by omega)
  have hleft : p-2*(k+1) = 2*(m-1-k)+1 := by omega
  have hright : 1 / ((2*(k+1) : ℕ) : ℚ) = inverseWeight 1 k / 2 := by
    simp only [inverseWeight, pow_one, Nat.cast_mul, Nat.cast_ofNat, div_div]
    rw [mul_comm (2 : ℚ)]
  rw [hleft, hright] at h
  have hh := h.mul_left (hf (m-1-k) (by omega))
  convert hh using 1 <;> simp only [inverseWeight, pow_one] <;> ring

private lemma parity_even_odd_and_even_even_odd {p m : ℕ} [Fact p.Prime]
    (hp : p = 2*m+1) (h5 : 5 ≤ p) :
    let E := evenWeight 1
    let O := oddWeight 1
    let q := fermatQuotient p
    let B := bernoulli (p-3)
    Cong p 1 (orderedDouble E O (2*m)) (-q^2) ∧
      Cong p 1 (orderedTriple E E O (2*m)) (q^3/2+B/4) := by
  dsimp only
  let R := integralRat p
  let q := fermatQuotient p
  let B := bernoulli (p-3)
  have h₂ := integralRat_inv_of_lt (p := p) (a := 2) (by omega) (by omega)
  have h₄ : (1/4 : ℚ) ∈ R := by convert R.pow_mem h₂ 2 using 1 <;> norm_num
  have hhh := harmonic_half_repeated hp h5
  have hEO : orderedDouble (evenWeight 1) (oddWeight 1) (2*m) =
      1/2 * ∑ k ∈ range m, harmonic 1 k * inverseWeight 1 (2*k) := by
    unfold orderedDouble
    rw [sum_pairs, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [odd_weight_odd, odd_weight_even, even_weight_sum]
    ring
  have hEEO : orderedTriple (evenWeight 1) (evenWeight 1) (oddWeight 1) (2*m) =
      1/4 * ∑ k ∈ range m, orderedHarmonic 1 1 k * inverseWeight 1 (2*k) := by
    unfold orderedTriple
    rw [sum_pairs, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [odd_weight_odd, odd_weight_even, even_weight_pair]
    ring
  constructor
  · rw [hEO]
    have h := odd_reciprocal_weighted_reflect hp (f := harmonic 1)
      (fun k hk ↦ harmonic_integral (by omega) 1)
    rw [harmonic_triangle_two_prefix] at h
    have h' : Cong p 1 (1/2 * ∑ k ∈ range m, harmonic 1 k * inverseWeight 1 (2*k))
      (-1/2 * orderedHarmonic 1 1 m) := by
      convert h.mul_left h₂ using 1 <;> ring
    exact h'.trans (by convert hhh.1.mul_left (R.neg_mem h₂) using 1 <;> ring)
  · rw [hEEO]
    have h := odd_reciprocal_weighted_reflect hp (f := orderedHarmonic 1 1)
      (fun k hk ↦ ordered_harmonic_integral (by omega) 1 1)
    rw [harmonic_triangle_three_prefix] at h
    have h₃₈ : (-3/8 : ℚ) ∈ R := by
      convert R.mul_mem (R.neg_mem (integralRat_nat 3)) (R.pow_mem h₂ 3) using 1 <;> norm_num
    have h' : Cong p 1 (1/4 * ∑ k ∈ range m, orderedHarmonic 1 1 k * inverseWeight 1 (2*k))
      (-3/8 * orderedTriple (inverseWeight 1) (inverseWeight 1) (inverseWeight 1) m) := by
      convert h.mul_left h₄ using 1 <;> ring
    exact h'.trans (by convert hhh.2.mul_left h₃₈ using 1 <;> ring)

private lemma parity_triple_reflected {p m : ℕ} [Fact p.Prime] (hp : p = 2*m+1) :
    let E := evenWeight 1
    let O := oddWeight 1
    Cong p 1 (orderedTriple E O O (2*m)) (-orderedTriple E E O (2*m)) ∧
      Cong p 1 (orderedTriple E O E (2*m)) (-orderedTriple O E O (2*m)) := by
  dsimp only
  have hE (i : ℕ) (hi : i < 2*m) :
      Cong p 1 (evenWeight 1 (2*m-1-i)) (-oddWeight 1 i) := by
    simpa only [pow_one, neg_one_mul] using even_weight_reflect hp hi 1
  have hO (i : ℕ) (hi : i < 2*m) :
      Cong p 1 (oddWeight 1 (2*m-1-i)) (-evenWeight 1 i) := by
    simpa only [pow_one, neg_one_mul] using odd_weight_reflect hp hi 1
  let R := integralRat p
  have hEI (i : ℕ) (hi : i < 2*m) : -evenWeight 1 i ∈ R :=
    R.neg_mem (even_weight_integral (by omega) 1)
  have hOI (i : ℕ) (hi : i < 2*m) : -oddWeight 1 i ∈ R :=
    R.neg_mem (odd_weight_integral (by omega) 1)
  have hER (i : ℕ) (hi : i < 2*m) : evenWeight 1 (2*m-1-i) ∈ R :=
    even_weight_integral (by omega) 1
  have hOR (i : ℕ) (hi : i < 2*m) : oddWeight 1 (2*m-1-i) ∈ R :=
    odd_weight_integral (by omega) 1
  constructor
  · rw [orderedTriple_reflect (evenWeight 1) (oddWeight 1) (oddWeight 1)]
    simpa only [orderedTriple, orderedDouble, sum_neg_distrib, neg_mul, mul_neg, neg_neg] using
      Cong.orderedTriple hO hO hE hEI hEI hOR hER
  · rw [orderedTriple_reflect (evenWeight 1) (oddWeight 1) (evenWeight 1)]
    simpa only [orderedTriple, orderedDouble, sum_neg_distrib, neg_mul, mul_neg, neg_neg] using
      Cong.orderedTriple hE hO hE hOI hEI hOR hER

private lemma parity_weight_three_triples {p m : ℕ} [Fact p.Prime] (hp : p = 2*m+1) (h5 : 5 ≤ p) :
    let E := evenWeight 1
    let O := oddWeight 1
    let q := fermatQuotient p
    let B := bernoulli (p-3)
    Cong p 1 (orderedTriple E E O (2*m)) (q^3/2+B/4) ∧
      Cong p 1 (orderedTriple E O O (2*m)) (-q^3/2-B/4) ∧
      Cong p 1 (orderedTriple O E O (2*m)) (B/16) ∧
      Cong p 1 (orderedTriple O O O (2*m)) (q^3/6+B/12) := by
  dsimp only
  let R := integralRat p
  let E := evenWeight 1
  let O := oddWeight 1
  let q := fermatQuotient p
  let B := bernoulli (p-3)
  have hq : q ∈ R := fermatQuotient_integral (by omega)
  have h₂ := integralRat_inv_of_lt (p := p) (a := 2) (by omega) (by omega)
  have h₃ := integralRat_inv_of_lt (p := p) (a := 3) (by omega) (by omega)
  have h₆ : (6 : ℚ)⁻¹ ∈ R := by convert R.mul_mem h₂ h₃ using 1 <;> norm_num
  have hsingle := parity_single_sums hp h5
  have hE1 := hsingle.1
  have hO1 := hsingle.2.2.2.1
  have hO2 := hsingle.2.2.2.2.1
  have hO3 := hsingle.2.2.2.2.2
  have hG := parity_even_odd_and_even_even_odd hp h5
  have hEEO := hG.2
  have hreflect := parity_triple_reflected hp
  have hEOO : Cong p 1 (orderedTriple E O O (2*m)) (-q^3/2-B/4) := by
    convert hreflect.1.trans hEEO.neg using 1 <;> (try dsimp only [E,O,q,B]) <;> ring
  have hOEO : Cong p 1 (orderedTriple O E O (2*m)) (B/16) := by
    have hP : orderedDouble (fun i ↦ E i ^ 2) O (2*m) =
        orderedDouble (evenWeight 2) O (2*m) := by
      have he : (fun i ↦ E i ^ 2) = evenWeight 2 := by
        funext i
        simp only [E, evenWeight]
        split_ifs
        · exact inverse_weight_pow 2 i
        · norm_num
      rw [he]
    have hZ : orderedDouble E (fun i ↦ E i * O i) (2*m) = 0 := by
      simp only [E,O,even_odd_weight_disjoint,orderedDouble,mul_zero,sum_const_zero]
    have hEq := orderedTriple_insert E O (2*m)
    rw [hP,hZ,add_zero] at hEq
    have hI : orderedDouble E O (2*m) ∈ R := by
      refine R.sum_mem fun j hj ↦ ?_
      have hj' := mem_range.mp hj
      exact R.mul_mem (R.sum_mem fun i hi ↦ even_weight_integral (by have := mem_range.mp hi; omega) 1)
        (odd_weight_integral (by omega) 1)
    have hProd := hE1.mul hG.1 (R.neg_mem hq) hI
    change Cong p 1 ((∑ i ∈ range (2*m), E i) * orderedDouble E O (2*m)) _ at hProd
    rw [hEq] at hProd
    have hPair := (parity_weight_three_pairs hp h5).2.2.2.2.2
    have hEOE : Cong p 1 (orderedTriple E O E (2*m)) (-B/16) := by
      convert (hProd.sub (hEEO.mul_left (integralRat_nat 2))).sub hPair using 1 <;>
        (try dsimp only [E,O,q,B]) <;> ring
    simpa only [neg_div,neg_neg] using (hreflect.2.symm.trans hEOE).neg
  have hOOO : Cong p 1 (orderedTriple O O O (2*m)) (q^3/6+B/12) := by
    have h22 (i : ℕ) : O i ^ 2 = oddWeight 2 i := by rw [pow_two]; exact odd_weight_mul 1 1 i
    have h33 (i : ℕ) : O i ^ 3 = oddWeight 3 i := by
      rw [show 3=2+1 by omega, pow_succ, h22]
      exact odd_weight_mul 2 1 i
    have hEq := orderedTriple_cube O (2*m)
    simp only [h22,h33] at hEq
    have hOI : 3 * (∑ i ∈ range (2*m), O i) ∈ R :=
      R.mul_mem (integralRat_nat 3) (R.sum_mem fun i hi ↦ odd_weight_integral (by have := mem_range.mp hi; omega) 1)
    have h := ((hO1.pow hq 3).sub (hO2.mul_left hOI)).add (hO3.mul_left (integralRat_nat 2))
    have h' : Cong p 1 (6*orderedTriple O O O (2*m)) (q^3+B/2) := by
      rw [hEq]
      convert h using 1 <;> simp only [mul_zero] <;> (try dsimp only [O,q,B]) <;> ring
    convert h'.mul_div h₆ using 1 <;> (try dsimp only [q,B]) <;> ring
  exact ⟨hEEO,hEOO,hOEO,hOOO⟩


private def oddHarmonicDifference (k : ℕ) : ℚ :=
  2 * harmonic 1 k - harmonic 1 (2*k+1)

private def harmonicKernelValue (k : ℕ) : ℚ :=
  harmonic 2 k + (oddHarmonicDifference k)^2 / 2 + harmonic 2 (2*k+1) / 2

private def harmonicKernelSum (m : ℕ) : ℚ :=
  ∑ k ∈ range m, harmonicKernelValue k * inverseWeight 1 (2*k)

private def oddSquareWeighted (m : ℕ) : ℚ :=
  ∑ k ∈ range m, harmonic 2 k * inverseWeight 1 (2*k)

private def oddPrefixPairWeighted (m : ℕ) : ℚ :=
  ∑ k ∈ range m, (harmonic 1 (2*k)^2 - harmonic 2 (2*k)) * inverseWeight 1 (2*k)

private lemma harmonic_by_parity (s n : ℕ) :
    harmonic s n = (∑ i ∈ range n, evenWeight s i) + ∑ i ∈ range n, oddWeight s i := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ (inverse_weight_split s i).symm

private lemma even_weight_mul (s t i : ℕ) : evenWeight s i * evenWeight t i = evenWeight (s+t) i := by
  unfold evenWeight
  split_ifs
  · exact inverse_weight_mul s t i
  · rw [zero_mul]

private lemma odd_summation (f : ℕ → ℚ) (s m : ℕ) :
    (∑ i ∈ range (2*m), f i * oddWeight s i) =
      ∑ k ∈ range m, f (2*k) * inverseWeight s (2*k) := by
  rw [sum_pairs]
  simp only [odd_weight_even, odd_weight_odd, mul_zero, add_zero]

private lemma odd_weight_sum (s m : ℕ) :
    (∑ i ∈ range (2*m), oddWeight s i) = ∑ k ∈ range m, inverseWeight s (2*k) := by
  simpa only [one_mul] using odd_summation (fun _ ↦ 1) s m

private lemma ordered_double_on_odds (f : ℕ → ℚ) (s m : ℕ) :
    orderedDouble f (oddWeight s) (2*m) =
      ∑ k ∈ range m, (∑ i ∈ range (2*k), f i) * inverseWeight s (2*k) :=
  odd_summation _ s m

private lemma ordered_triple_on_odds (f g : ℕ → ℚ) (s m : ℕ) :
    orderedTriple f g (oddWeight s) (2*m) =
      ∑ k ∈ range m, orderedDouble f g (2*k) * inverseWeight s (2*k) :=
  odd_summation _ s m

private lemma harmonic_kernel_value_by_parity (k : ℕ) :
    let E := evenWeight 1
    let O := oddWeight 1
    let e s := ∑ i ∈ range (2*k), evenWeight s i
    let o s := ∑ i ∈ range (2*k), oddWeight s i
    harmonicKernelValue k = 9 * orderedDouble E E (2*k) + orderedDouble O O (2*k) -
      3*orderedDouble E O (2*k) - 3*orderedDouble O E (2*k) +
      9*e 2 + o 2 + (-3*e 1 + o 1)*inverseWeight 1 (2*k) + inverseWeight 1 (2*k)^2 := by
  dsimp only
  let E := evenWeight 1
  let O := oddWeight 1
  let e (s : ℕ) := ∑ i ∈ range (2*k), evenWeight s i
  let o (s : ℕ) := ∑ i ∈ range (2*k), oddWeight s i
  let r := inverseWeight 1 (2*k)
  have hH₁ : harmonic 1 k = 2 * e 1 := by dsimp only [e]; rw [even_weight_sum]; ring
  have hH₂ : harmonic 2 k = 4 * e 2 := by dsimp only [e]; rw [even_weight_sum]; ring
  have hpref (s : ℕ) : harmonic s (2*k+1) = e s + o s + inverseWeight s (2*k) := by
    rw [harmonic_succ, harmonic_by_parity s (2*k)]
    rfl
  have hEE := orderedDouble_stuffle E E (2*k)
  simp only [E, even_weight_mul] at hEE
  have hOO := orderedDouble_stuffle O O (2*k)
  simp only [O, odd_weight_mul] at hOO
  have hEO := orderedDouble_stuffle E O (2*k)
  simp only [E, O, even_odd_weight_disjoint, sum_const_zero, add_zero] at hEO
  change e 1 * e 1 = orderedDouble E E (2*k) + orderedDouble E E (2*k) + e 2 at hEE
  change o 1 * o 1 = orderedDouble O O (2*k) + orderedDouble O O (2*k) + o 2 at hOO
  change e 1 * o 1 = orderedDouble E O (2*k) + orderedDouble O E (2*k) at hEO
  rw [harmonicKernelValue, oddHarmonicDifference, hH₁, hH₂, hpref 1, hpref 2, ← inverse_weight_pow 2]
  change 4*e 2 + (2*(2*e 1)-(e 1+o 1+r))^2/2 + (e 2+o 2+r^2)/2 = _
  linear_combination (9/2 : ℚ)*hEE + (1/2 : ℚ)*hOO - 3*hEO

private lemma harmonic_kernel_sum_by_parity (m : ℕ) :
    let E := evenWeight
    let O := oddWeight
    harmonicKernelSum m =
      9*orderedTriple (E 1) (E 1) (O 1) (2*m) + orderedTriple (O 1) (O 1) (O 1) (2*m) -
      3*orderedTriple (E 1) (O 1) (O 1) (2*m) - 3*orderedTriple (O 1) (E 1) (O 1) (2*m) +
      9*orderedDouble (E 2) (O 1) (2*m) + orderedDouble (O 2) (O 1) (2*m) -
      3*orderedDouble (E 1) (O 2) (2*m) + orderedDouble (O 1) (O 2) (2*m) +
      ∑ i ∈ range (2*m), O 3 i := by
  dsimp only
  rw [odd_weight_sum 3 m, ordered_double_on_odds (evenWeight 2) 1 m, ordered_double_on_odds (oddWeight 2) 1 m,
    ordered_double_on_odds (evenWeight 1) 2 m, ordered_double_on_odds (oddWeight 1) 2 m]
  simp only [harmonicKernelSum, ordered_triple_on_odds,
    mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [harmonic_kernel_value_by_parity, ← inverse_weight_pow 2, ← inverse_weight_pow 3]
  dsimp only
  ring

private lemma odd_square_weighted_by_parity (m : ℕ) :
    oddSquareWeighted m = 4 * orderedDouble (evenWeight 2) (oddWeight 1) (2*m) := by
  rw [oddSquareWeighted, ordered_double_on_odds, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [even_weight_sum]
  ring

private lemma odd_prefix_pair_by_parity (m : ℕ) :
    let E := evenWeight 1
    let O := oddWeight 1
    oddPrefixPairWeighted m = 2 * (orderedTriple E E O (2*m) + orderedTriple E O O (2*m) +
      orderedTriple O E O (2*m) + orderedTriple O O O (2*m)) := by
  dsimp only
  simp only [oddPrefixPairWeighted, ordered_triple_on_odds, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have hk := ordered_harmonic_stuffle 1 1 (2*k)
  rw [ordered_harmonic_by_parity] at hk
  linear_combination inverseWeight 1 (2*k) * hk

private lemma weighted_harmonic_evaluations {p m : ℕ} [Fact p.Prime] (hp : p = 2*m+1) (h5 : 5 ≤ p) :
    let q := fermatQuotient p
    let B := bernoulli (p-3)
    Cong p 1 (harmonicKernelSum m) (37/6*q^3-113/48*B) ∧
      Cong p 1 (oddSquareWeighted m) (-7/4*B) ∧
      Cong p 1 (oddPrefixPairWeighted m) (q^3/3+7*B/24) := by
  dsimp only
  obtain ⟨hEEO,hEOO,hOEO,hOOO⟩ := parity_weight_three_triples hp h5
  obtain ⟨_,_,hO₁₂,hO₂₁,hE₁O₂,hE₂O₁⟩ := parity_weight_three_pairs hp h5
  have hO₃ := (parity_single_sums hp h5).2.2.2.2.2
  constructor
  · rw [harmonic_kernel_sum_by_parity]
    have hT := (((hEEO.mul_left (integralRat_nat 9)).add hOOO).sub
      (hEOO.mul_left (integralRat_nat 3))).sub (hOEO.mul_left (integralRat_nat 3))
    have hP := (((hE₂O₁.mul_left (integralRat_nat 9)).add hO₂₁).sub
      (hE₁O₂.mul_left (integralRat_nat 3))).add hO₁₂
    convert (hT.add hP).add hO₃ using 1 <;> (try dsimp only) <;> ring
  constructor
  · rw [odd_square_weighted_by_parity]
    convert hE₂O₁.mul_left (integralRat_nat 4) using 1 <;> ring
  · rw [odd_prefix_pair_by_parity]
    convert (((hEEO.add hEOO).add hOEO).add hOOO).mul_left (integralRat_nat 2) using 1 <;> ring

private lemma weighted_kernel_interior {p m : ℕ} [Fact p.Prime]
    (hp : p = 2 * m + 1) (h7 : 7 ≤ p) :
    Cong p 1 (∑ j ∈ range m, (central j : ℚ) * ∑ k ∈ Icc j (2 * j), weightedKernel j k)
      (37 / 6 * fermatQuotient p ^ 3 - 113 / 48 * bernoulli (p - 3)) := by
  have h := (weighted_harmonic_evaluations hp (by omega)).1
  convert h using 1
  unfold harmonicKernelSum
  refine sum_congr rfl fun j _ ↦ ?_
  rw [weighted_kernel_sum]
  simp only [harmonicKernelValue, oddHarmonicDifference, inverseWeight, pow_one,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, mul_one_div]


private lemma harmonic_square_prefix_reflect {p m a : ℕ} [Fact p.Prime]
    (hp : p = 2 * m + 1) (h5 : 5 ≤ p) (ha : 0 < a) (hap : a < p) :
    Cong p 1 (harmonic 2 (p - a - 1)) (-harmonic 2 a) := by
  let R := integralRat p
  let F (i : ℕ) : ℚ := 1 / ((p - (i + 1) : ℕ) : ℚ) ^ 2
  have hsplit : harmonic 2 (p - 1) = harmonic 2 (p - a - 1) + ∑ i ∈ range a, F i := by
    simp only [harmonic]
    conv_lhs => rw [show p - 1 = (p - a - 1) + a by omega, sum_range_add]
    congr 1
    rw [← sum_range_reflect (fun i ↦ (1 : ℚ) / (((p - a - 1 + i + 1 : ℕ) : ℚ) ^ 2)) a]
    refine sum_congr rfl fun i hi ↦ ?_
    have := mem_range.mp hi
    dsimp only [F]
    rw [show p - a - 1 + (a - 1 - i) + 1 = p - (i + 1) by omega]
  have hF : Cong p 1 (∑ i ∈ range a, F i) (harmonic 2 a) := by
    refine Cong.sum fun i hi ↦ ?_
    have := mem_range.mp hi
    have hrec := reciprocal_pow_integral (p := p) (a := i + 1) (by omega) (by omega) 1
    rw [pow_one] at hrec
    simpa only [F, div_pow, one_pow, neg_sq] using
      (inverse_reflect_mod (p := p) (a := i + 1) (by omega) (by omega)).pow (R.neg_mem hrec) 2
  have hcoef : 2 / 3 * bernoulli (p - 3) ∈ R := by
    rw [div_eq_mul_inv]
    exact R.mul_mem (R.mul_mem (integralRat_nat 2)
      (integralRat_inv_of_lt (a := 3) (by omega) (by omega))) (bernoulli_integral (by omega))
  have hzero : Cong p 1 (2 / 3 * (p : ℚ) * bernoulli (p - 3)) 0 :=
    Cong.of_error (t := 2 / 3 * bernoulli (p - 3)) (by rw [pow_one]; ring) hcoef
  have hfull := ((reciprocal_squares_full hp h5).descend (by omega : 1 ≤ 2)).trans hzero
  have h := ((Cong.refl (harmonic 2 (p - a - 1))).add hF).symm
  rw [← hsplit] at h
  convert (h.trans hfull).sub (Cong.refl (harmonic 2 a)) using 1 <;> ring

private lemma second_weight_reflected {p m : ℕ} [Fact p.Prime]
    (hp : p = 2 * m + 1) (h5 : 5 ≤ p) :
    Cong p 1 (secondWeight p)
      (∑ k ∈ range (p - 1), (-1 : ℚ) ^ k * (franel k : ℚ) * harmonic 2 (k + 1) / (k + 1)) := by
  let R := integralRat p
  let F (k : ℕ) : ℚ := (franel k : ℚ) / (k * 8 ^ k) * harmonic 2 (k - 1)
  have hI : Icc 1 (p - 1) = Ico 1 p := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  have hSum : secondWeight p = ∑ k ∈ range (p - 1), F (p - (k + 1)) := by
    rw [secondWeight, hI, sum_Ico_eq_sum_range]
    change (∑ k ∈ range (p - 1), F (1 + k)) = _
    rw [← sum_range_reflect (fun k ↦ F (1 + k)) (p - 1)]
    exact sum_congr rfl fun k hk ↦ by
      have := mem_range.mp hk
      rw [show 1 + (p - 1 - 1 - k) = p - (k + 1) by omega]
  have h8i : (8 : ℚ)⁻¹ ∈ R := by
    have hi := integralRat_inv_of_lt (p := p) (a := 2) (by omega) (by omega)
    convert R.pow_mem hi 3 using 1 <;> norm_num
  have hsgnI : (-1 : ℚ) ∈ R := R.neg_mem R.one_mem
  rw [hSum]
  refine Cong.sum fun k hk ↦ ?_
  have hkp := mem_range.mp hk
  let b := p - (k + 1)
  have hb0 : 0 < b := by dsimp only [b]; omega
  have hb : b < p := by dsimp only [b]; omega
  have hsy : p - 1 - b = k := by dsimp only [b]; omega
  have hs : (-1 : ℚ) ^ b = (-1 : ℚ) ^ k := by
    have he : k + b = 2 * m := by dsimp only [b]; omega
    apply mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℚ) ≠ 0))
    rw [← pow_add, he, pow_mul, ← pow_add, ← two_mul, pow_mul]
    norm_num
  have hF : Cong p 1 ((franel b : ℚ) / 8 ^ b) ((-1 : ℚ) ^ k * (franel k : ℚ)) := by
    have hi : ((8 : ℚ) ^ b)⁻¹ ∈ R := by rw [← inv_pow]; exact R.pow_mem h8i b
    have h := (franel_reflect hp hb).mul_div hi
    rw [hsy] at h
    have he : (-8 : ℚ) ^ b = (-1 : ℚ) ^ b * 8 ^ b := by
      rw [← mul_pow]
      norm_num
    rw [he, hs, mul_right_comm, mul_div_cancel_right₀ _ (by positivity)] at h
    exact h
  have hFI := R.mul_mem (R.pow_mem hsgnI k) (integralRat_nat (franel k))
  have hbI : 1 / (b : ℚ) ∈ R := by
    simpa only [pow_one] using reciprocal_pow_integral hb0 hb 1
  have h := (hF.mul (inverse_reflect_mod (p := p) (a := k + 1) (by omega) (by omega)) hFI hbI).mul
    (harmonic_square_prefix_reflect hp h5 (a := k + 1) (by omega) (by omega))
    (R.mul_mem hFI (R.neg_mem (by
      simpa only [pow_one] using reciprocal_pow_integral (p := p) (a := k + 1) (by omega) (by omega) 1)))
    (harmonic_integral (p := p) (n := b - 1) (by omega) 2)
  convert h using 1 <;> simp only [F, b, Nat.cast_add, Nat.cast_one] <;> ring

private lemma weighted_strehl (N : ℕ) :
    (∑ k ∈ range N, (-1 : ℚ) ^ k * (franel k : ℚ) * harmonic 2 (k + 1) / (k + 1)) =
      ∑ j ∈ range N, (central j : ℚ) * ∑ k ∈ Icc j (min (2 * j) (N - 1)), weightedKernel j k := by
  let K (k j : ℕ) : ℚ := (central j : ℚ) * weightedKernel j k
  calc
    _ = ∑ k ∈ range N, ∑ j ∈ range N, K k j := by
      refine sum_congr rfl fun k hk ↦ ?_
      have hkN := mem_range.mp hk
      rw [strehl, Nat.cast_sum, mul_sum, sum_mul, sum_div]
      refine (sum_congr rfl (fun j _ ↦ ?_)).trans
        (sum_subset (range_mono (show k + 1 ≤ N by omega)) (fun j _ hj ↦ ?_))
      · dsimp only [K, weightedKernel]
        push_cast
        ring
      · have hjk : k < j := by simpa only [mem_range, not_lt, Nat.succ_le_iff] using hj
        simp only [K, weightedKernel, Nat.choose_eq_zero_of_lt hjk, Nat.cast_zero, mul_zero, zero_mul,
          zero_div]
    _ = ∑ j ∈ range N, ∑ k ∈ range N, K k j := sum_comm
    _ = _ := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hjN := mem_range.mp hj
      dsimp only [K]
      rw [← mul_sum]
      refine congrArg ((central j : ℚ) * ·) (sum_subset (fun k hk ↦ ?_) (fun k hk hn ↦ ?_)).symm
      · have hmax := (mem_Icc.mp hk).2
        have := (le_min_iff.mp hmax).2
        exact mem_range.mpr (by omega)
      · have hkN := mem_range.mp hk
        rw [mem_Icc, le_min_iff] at hn
        by_cases hkj : k < j
        · simp [weightedKernel, Nat.choose_eq_zero_of_lt hkj]
        · have hjk : j < k - j := by omega
          simp [weightedKernel, Nat.choose_eq_zero_of_lt hjk]

private lemma second_weight_reindex {p m : ℕ} [Fact p.Prime]
    (hp : p = 2 * m + 1) (h5 : 5 ≤ p) :
    Cong p 1 (secondWeight p)
      ((∑ j ∈ range m, (central j : ℚ) * ∑ k ∈ Icc j (2 * j), weightedKernel j k) +
        (central m : ℚ) * ∑ k ∈ Icc m (p - 2), weightedKernel m k) := by
  let R := integralRat p
  let S (j : ℕ) : ℚ := ∑ k ∈ Icc j (min (2 * j) (p - 1 - 1)), weightedKernel j k
  have h := second_weight_reflected hp h5
  rw [weighted_strehl] at h
  have htail (j : ℕ) (hj : j < p - 1) (hjm : m < j) : Cong p 1 ((central j : ℚ) * S j) 0 := by
    have hd := (Fact.out : p.Prime).dvd_choose_add (a := j) (b := j) (by omega) (by omega) (by omega)
    obtain ⟨c, hc⟩ := hd
    have hc' : central j = p * c := by rw [central, two_mul, ← hc]
    have hc0 : Cong p 1 (central j : ℚ) 0 := by
      apply Cong.of_error (t := (c : ℚ))
      · simp [hc']
      · exact integralRat_nat c
    have hSI : S j ∈ R := by
      refine R.sum_mem fun k hk ↦ ?_
      have hk' := (le_min_iff.mp (mem_Icc.mp hk).2).2
      have hkP : k + 1 < p := by omega
      have hsgnI : (-1 : ℚ) ∈ R := R.neg_mem R.one_mem
      have hI := R.mul_mem (R.mul_mem (R.mul_mem (R.pow_mem hsgnI k)
        (integralRat_nat (k.choose j))) (integralRat_nat (j.choose (k - j))))
        (harmonic_integral hkP 2)
      simpa only [weightedKernel, Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using
        R.mul_mem hI (integralRat_inv_of_lt (a := k + 1) (by omega) hkP)
    simpa only [zero_mul] using hc0.mul_right hSI
  have hcut : Cong p 1 (∑ j ∈ range (p - 1), (central j : ℚ) * S j)
      (∑ j ∈ range (p - 1), if j < m + 1 then (central j : ℚ) * S j else 0) := by
    refine Cong.sum fun j hj ↦ ?_
    split_ifs with h'
    · exact Cong.refl _
    · exact htail j (mem_range.mp hj) (by omega)
  have hsub : (∑ j ∈ range (m + 1), (central j : ℚ) * S j) =
      ∑ j ∈ range (p - 1), if j < m + 1 then (central j : ℚ) * S j else 0 := by
    have hh := sum_subset (range_mono (show m + 1 ≤ p - 1 by omega))
      (f := fun j ↦ if j < m + 1 then (central j : ℚ) * S j else 0)
      (fun j _ hj ↦ if_neg (by simpa only [mem_range] using hj))
    refine (sum_congr rfl (fun j hj ↦ ?_)).trans hh
    rw [if_pos (mem_range.mp hj)]
  rw [← hsub, sum_range_succ] at hcut
  have hf : (∑ j ∈ range m, (central j : ℚ) * S j) =
      ∑ j ∈ range m, (central j : ℚ) * ∑ k ∈ Icc j (2 * j), weightedKernel j k := by
    refine sum_congr rfl fun j hj ↦ ?_
    have := mem_range.mp hj
    dsimp only [S]
    rw [min_eq_left (by omega)]
  have hmid : S m = ∑ k ∈ Icc m (p - 2), weightedKernel m k := by
    dsimp only [S]
    rw [min_eq_right (by omega), show p - 1 - 1 = p - 2 by omega]
  rw [hf, hmid] at hcut
  exact h.trans hcut

private lemma second_weight_mod {p m : ℕ} [Fact p.Prime]
    (hp : p = 2 * m + 1) (h7 : 7 ≤ p) :
    Cong p 1 (secondWeight p) (-9 / 2 * fermatQuotient p ^ 3 + 5 / 16 * bernoulli (p - 3)) := by
  refine (second_weight_reindex hp (by omega)).trans ?_
  convert (weighted_kernel_interior hp h7).add (weighted_kernel_boundary hp h7) using 1 <;> ring

private lemma quadratic_product {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p)
    {ι : Type*} {s : Finset ι} {a b : ι → ℚ}
    (ha : ∀ i ∈ s, a i ∈ integralRat p) (hb : ∀ i ∈ s, b i ∈ integralRat p) :
    Cong p 3 (∏ i ∈ s, (1+(p : ℚ)*a i+(p : ℚ)^2*b i))
      (1 + (p : ℚ)*(∑ i ∈ s, a i) +
        (p : ℚ)^2*((∑ i ∈ s, b i) + ((∑ i ∈ s, a i)^2-(∑ i ∈ s, a i^2))/2)) := by
  classical
  let R := integralRat p
  have h₂ := integralRat_inv_of_lt (p := p) (a := 2) (by omega) (by omega)
  induction s using Finset.induction_on with
  | empty => simp [Cong.refl]
  | insert i s hi ih =>
    have hai := ha i (mem_insert_self i s)
    have hbi := hb i (mem_insert_self i s)
    have has : ∀ j ∈ s, a j ∈ R := fun j hj ↦ ha j (mem_insert_of_mem hj)
    have hbs : ∀ j ∈ s, b j ∈ R := fun j hj ↦ hb j (mem_insert_of_mem hj)
    have hfactor : 1+(p : ℚ)*a i+(p : ℚ)^2*b i ∈ R := by
      apply_rules [R.add_mem, R.one_mem, R.mul_mem, R.pow_mem, integralRat_nat, hai, hbi, mem_insert_self]
    let A := ∑ j ∈ s, a j
    let B := (∑ j ∈ s, b j) + (A^2-(∑ j ∈ s, a j^2))/2
    have hA : A ∈ R := R.sum_mem has
    have hB : B ∈ R := R.add_mem (R.sum_mem hbs) (R.mul_mem
      (R.sub_mem (R.pow_mem hA 2) (R.sum_mem fun j hj ↦ R.pow_mem (has j hj) 2)) h₂)
    rw [prod_insert hi]
    refine ((ih has hbs).mul_left hfactor).trans ?_
    simp only [sum_insert hi]
    apply Cong.of_error (t := a i*B + b i*A + (p : ℚ)*b i*B)
    · dsimp only [A,B]
      ring
    · apply_rules [R.add_mem, R.mul_mem, integralRat_nat, hA, hB, hai, hbi, mem_insert_self]

private lemma unit_one_sub_prime {p : ℕ} [Fact p.Prime] {x : ℚ}
    (hx : x ∈ integralRat p) : Rat.padicValuation p (1-(p : ℚ)*x) = 1 := by
  let v := Rat.padicValuation p
  have hv : v x ≤ 1 := hx
  have hp : v (p : ℚ) < 1 := by
    change Rat.padicValuation p (p : ℚ) < 1
    rw [Rat.padicValuation_self, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  apply v.map_one_sub_of_lt
  rw [map_mul]
  calc
    v (p : ℚ) * v x ≤ v (p : ℚ) * 1 := by gcongr
    _ = _ := mul_one _
    _ < 1 := hp

private lemma ratio_quadratic {p : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : x ∈ integralRat p) (hy : y ∈ integralRat p) :
    Cong p 3 ((1-(p : ℚ)*x)^3/(1-(p : ℚ)*y))
      (1+(p : ℚ)*(y-3*x)+(p : ℚ)^2*(y^2-3*x*y+3*x^2)) := by
  let R := integralRat p
  have hv := unit_one_sub_prime hy
  have hne : 1-(p : ℚ)*y ≠ 0 := by
    intro h
    rw [h, map_zero] at hv
    exact zero_ne_one hv
  apply Cong.of_error (t := (y-x)^3*(1-(p : ℚ)*y)⁻¹)
  · field_simp [hne]
    <;> ring
  · exact R.mul_mem (R.pow_mem (R.sub_mem hy hx) 3) (integralRat_inv_of_val_one hv)

private def shiftedOddReciprocal (i : ℕ) : ℚ := 2 * inverseWeight 1 (2*i+2)

private def dombRatioProduct (p k : ℕ) : ℚ :=
  ∏ i ∈ range k, (1-(p : ℚ)*inverseWeight 1 i)^3/(1-(p : ℚ)*shiftedOddReciprocal i)

private lemma domb_previous_term_exact {p k : ℕ} (hp : 1 ≤ p) (hk : k ≤ p-1) :
    dombTerm (p-1) k = (central (p-1) : ℚ)*inverseWeight 1 (2*k)*dombRatioProduct p k := by
  induction k with
  | zero => simp [dombTerm, central, inverseWeight, dombRatioProduct]
  | succ k ih =>
    have hProd : dombRatioProduct p (k+1) = dombRatioProduct p k *
        ((1-(p : ℚ)*inverseWeight 1 k)^3/(1-(p : ℚ)*shiftedOddReciprocal k)) := by
      simp only [dombRatioProduct, prod_range_succ]
    rw [domb_term_right, ih (by omega), hProd]
    simp only [shiftedOddReciprocal, inverseWeight, pow_one]
    have hd (i : ℕ) : ((2*i+1 : ℕ) : ℚ) = 2*(i : ℚ)+1 := by push_cast; ring
    rw [hd k, hd (k+1)]
    push_cast [Nat.cast_sub hp]
    have hk1 : (k : ℚ)+1 ≠ 0 := by positivity
    have hk2 : 2*(k : ℚ)+1 ≠ 0 := by positivity
    have hk3 : 2*(k : ℚ)+3 ≠ 0 := by positivity
    have hb : 2*((p : ℚ)-1-k)-1 ≠ 0 := by
      simpa only [Nat.cast_sub hp, Nat.cast_one] using two_sub_one_ne (p-1) k
    have hb' : 2*(k : ℚ)+3-2*(p : ℚ) ≠ 0 := by
      intro h
      apply hb
      linarith
    rw [show 2*((k : ℚ)+1)+1=2*(k : ℚ)+3 by ring,
      show 2*(k : ℚ)+2+1=2*(k : ℚ)+3 by ring]
    rw [show 2*((p : ℚ)-1-k)-1 = -(2*(k : ℚ)+3-2*(p : ℚ)) by ring]
    rw [show 1-(p : ℚ)*(2*(1/(2*(k : ℚ)+3))) =
      (2*(k : ℚ)+3-2*(p : ℚ))/(2*(k : ℚ)+3) by field_simp [hk3] <;> ring]
    field_simp [hk1,hk2,hk3,hb']
    <;> ring

private lemma domb_previous_split {p m : ℕ} (hp : p = 2*m+1) :
    (domb (p-1) : ℚ) = (central m : ℚ)^4 + 2*∑ k ∈ range m, dombTerm (p-1) k := by
  rw [show p-1=2*m by omega]
  unfold domb
  push_cast
  change (∑ k ∈ range (2*m+1), dombTerm (2*m) k) = _
  rw [show 2*m+1=m+(m+1) by omega, sum_range_add]
  have hr : (∑ j ∈ range (m+1), dombTerm (2*m) (m+j)) =
      ∑ j ∈ range (m+1), dombTerm (2*m) j := by
    rw [← sum_range_reflect (fun j ↦ dombTerm (2*m) (m+j)) (m+1)]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' := mem_range.mp hj
    rw [show m+((m+1)-1-j)=2*m-j by omega]
    exact domb_term_reflect (by omega)
  rw [hr, sum_range_succ, show dombTerm (2*m) m = (central m : ℚ)^4 by
    unfold dombTerm
    rw [show 2*m-m=m by omega, ← central]
    ring]
  ring

private lemma central_previous {p m : ℕ} [Fact p.Prime] (hp : p = 2*m+1) (h5 : 5 ≤ p) :
    Cong p 4 (central (p-1) : ℚ) (-(p : ℚ)*(1+2*(p : ℚ)+4*(p : ℚ)^2)) := by
  let R := integralRat p
  let x : ℚ := 1-2*(p : ℚ)
  have hval : Rat.padicValuation p x = 1 := by
    convert unit_one_sub_prime (p := p) (integralRat_nat (p := p) 2) using 1 <;> dsimp only [x] <;> ring
  have hx := integralRat_inv_of_val_one hval
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hval
    exact zero_ne_one hval
  have h₂ := integralRat_inv_of_lt (p := p) (a := 2) (by omega) (by omega)
  have h₃ := integralRat_inv_of_lt (p := p) (a := 3) (by omega) (by omega)
  have htail : -4/3*bernoulli (p-3) ∈ R := R.mul_mem
    (R.mul_mem (R.neg_mem (integralRat_nat 4)) h₃) (bernoulli_integral (by omega))
  have hmain : Cong p 3 (central p : ℚ) 2 := ((central_prime hp h5).descend (by omega)).trans (by
    convert (Cong.refl (2 : ℚ)).add (Cong.prime_multiple (n := 3) htail) using 1 <;> ring)
  have hC := central_cast_succ (p-1)
  rw [Nat.sub_add_cancel (show 1 ≤ p by omega), Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one] at hC
  have hp0 := prime_cast_ne_zero (p := p)
  have hC' : (central (p-1) : ℚ) = -(p : ℚ) * ((central p : ℚ) / 2 * x⁻¹) := by
    rw [hC, show 2*((p : ℚ)-1)+1 = -x by dsimp only [x]; ring, show (p : ℚ)-1+1=p by ring]
    field_simp [hp0,hx0]
    <;> ring
  rw [hC']
  have hpre : Cong p 3 (-((central p : ℚ)/2*x⁻¹)) (-x⁻¹) := by
    have h := ((hmain.mul_div h₂).mul_right hx).neg
    norm_num at h
    exact h
  have htail := ratio_quadratic (p := p) (x := 0) (y := 2) R.zero_mem (integralRat_nat 2)
  have htail' : Cong p 3 (-x⁻¹) (-(1+2*(p : ℚ)+4*(p : ℚ)^2)) := by
    convert htail.neg using 1 <;> (try dsimp only [x]) <;> ring
  convert (hpre.trans htail').mul_prime_pow 1 using 1 <;> rw [pow_one] <;> ring


private lemma shifted_odd_sum (s k : ℕ) :
    (∑ i ∈ range k, shiftedOddReciprocal i ^ s) =
      2^s * harmonic s (2*k+1) - harmonic s k - 2^s := by
  have h := harmonic_by_parity s (2*k+1)
  have ho : (∑ i ∈ range (2*k+1), oddWeight s i) =
      (∑ i ∈ range k, inverseWeight s (2*i+2)) + 1 := by
    rw [sum_range_succ, odd_weight_sum, odd_weight_even]
    have hh := sum_range_succ' (fun i ↦ inverseWeight s (2*i)) k
    rw [sum_range_succ] at hh
    rw [hh]
    simp only [inverseWeight, Nat.mul_zero, Nat.zero_add, Nat.cast_one, one_pow, div_one]
    refine congrArg (· + 1) (sum_congr rfl fun j _ ↦ ?_)
    rw [show 2*(j+1)=2*j+2 by omega]
  rw [even_weight_sum_next, ho] at h
  have h2 : (2 : ℚ)^s ≠ 0 := by positivity
  have h' := congrArg (fun z : ℚ ↦ (2 : ℚ)^s * z) h
  rw [mul_add, show (2 : ℚ)^s * (harmonic s k / (2 : ℚ)^s) = harmonic s k by
    rw [mul_comm, div_mul_cancel₀ _ h2]] at h'
  simp only [shiftedOddReciprocal, mul_pow, inverse_weight_pow, ← mul_sum]
  linear_combination -h'

private lemma domb_ratio_product_integral {p k : ℕ} [Fact p.Prime] (hk : 2*k+1 < p) :
    dombRatioProduct p k ∈ integralRat p := by
  unfold dombRatioProduct
  let R := integralRat p
  refine R.prod_mem fun i hi ↦ ?_
  have hir := mem_range.mp hi
  have hx : inverseWeight 1 i ∈ R := reciprocal_pow_integral (by omega) (by omega) 1
  have hy : shiftedOddReciprocal i ∈ R := R.mul_mem (integralRat_nat 2) (reciprocal_pow_integral (by omega) (by omega) 1)
  rw [div_eq_mul_inv]
  exact R.mul_mem (R.pow_mem (R.sub_mem R.one_mem (R.mul_mem (integralRat_nat p) hx)) 3)
    (integralRat_inv_of_val_one (unit_one_sub_prime hy))

private lemma domb_ratio_cong {p m k : ℕ} [Fact p.Prime] (hp : p = 2*m+1)
    (h5 : 5 ≤ p) (hk : k < m) :
    Cong p 3 ((1+2*(p : ℚ)+4*(p : ℚ)^2)*dombRatioProduct p k)
      (1-2*(p : ℚ)*oddHarmonicDifference k +
        (p : ℚ)^2*(4*harmonicKernelValue k-6*harmonic 2 k)) := by
  let R := integralRat p
  let x := inverseWeight 1
  let y := shiftedOddReciprocal
  let a (i : ℕ) := y i - 3*x i
  let b (i : ℕ) := y i ^ 2 - 3*x i*y i + 3*x i^2
  let L := oddHarmonicDifference k
  let D := 2*harmonic 2 (2*k+1) - 2*harmonic 2 k - 2
  have hx (i : ℕ) (hi : i < k) : x i ∈ R := reciprocal_pow_integral (by omega) (by omega) 1
  have hy (i : ℕ) (hi : i < k) : y i ∈ R :=
    R.mul_mem (integralRat_nat 2) (reciprocal_pow_integral (by omega) (by omega) 1)
  have ha (i : ℕ) (hi : i ∈ range k) : a i ∈ R :=
    R.sub_mem (hy i (mem_range.mp hi)) (R.mul_mem (integralRat_nat 3) (hx i (mem_range.mp hi)))
  have hb (i : ℕ) (hi : i ∈ range k) : b i ∈ R := by
    have h := hx i (mem_range.mp hi)
    have h' := hy i (mem_range.mp hi)
    exact R.add_mem (R.sub_mem (R.pow_mem h' 2) (R.mul_mem (R.mul_mem (integralRat_nat 3) h) h'))
      (R.mul_mem (integralRat_nat 3) (R.pow_mem h 2))
  have hfacI (i : ℕ) (hi : i ∈ range k) : 1+(p : ℚ)*a i+(p : ℚ)^2*b i ∈ R :=
    R.add_mem (R.add_mem R.one_mem (R.mul_mem (integralRat_nat p) (ha i hi)))
      (R.mul_mem (R.pow_mem (integralRat_nat p) 2) (hb i hi))
  have hprod := (Cong.prod hfacI (fun i hi ↦ ratio_quadratic (hx i (mem_range.mp hi)) (hy i (mem_range.mp hi)))).trans
    (quadratic_product h5 ha hb)
  have hA : (∑ i ∈ range k, a i) = -2*(L+1) := by
    have hySum : (∑ i ∈ range k, y i) = 2*harmonic 1 (2*k+1)-harmonic 1 k-2 := by
      simpa only [pow_one, y] using shifted_odd_sum 1 k
    simp only [a,sum_sub_distrib, ← mul_sum, hySum]
    change 2^1*harmonic 1 (2*k+1) - harmonic 1 k - 2^1 - 3*harmonic 1 k = _
    dsimp only [L,oddHarmonicDifference]
    ring
  have hB : (∑ i ∈ range k, b i) - (∑ i ∈ range k, a i^2)/2 = D := by
    rw [sum_div, ← sum_sub_distrib]
    calc
      _ = ∑ i ∈ range k, (y i^2/2 - (3/2)*x i^2) := by
        refine sum_congr rfl fun i _ ↦ ?_
        dsimp only [a,b]
        ring
      _ = (∑ i ∈ range k, y i^2)/2 - (3/2)*(∑ i ∈ range k, x i^2) := by
        rw [sum_sub_distrib, sum_div, mul_sum]
      _ = _ := by
        simp only [y,x,shifted_odd_sum,inverse_weight_pow]
        change (2^2*harmonic 2 (2*k+1)-harmonic 2 k-2^2)/2 - (3/2)*harmonic 2 k = _
        dsimp only [D]
        ring
  rw [show (∑ i ∈ range k, b i) + ((∑ i ∈ range k, a i)^2 - (∑ i ∈ range k, a i^2))/2 =
    (∑ i ∈ range k, a i)^2/2 + ((∑ i ∈ range k, b i)-(∑ i ∈ range k, a i^2)/2) by ring, hA, hB] at hprod
  have hl : L ∈ R := R.sub_mem (R.mul_mem (integralRat_nat 2) (harmonic_integral (by omega) 1))
    (harmonic_integral (by omega) 1)
  have hD : D ∈ R := R.sub_mem (R.sub_mem
    (R.mul_mem (integralRat_nat 2) (harmonic_integral (by omega) 2))
    (R.mul_mem (integralRat_nat 2) (harmonic_integral (by omega) 2))) (integralRat_nat 2)
  let A := -2*(L+1)
  let B := 2*(L+1)^2 + D
  have hA' : A ∈ R := R.mul_mem (R.neg_mem (integralRat_nat 2)) (R.add_mem hl R.one_mem)
  have hB' : B ∈ R := R.add_mem (R.mul_mem (integralRat_nat 2) (R.pow_mem (R.add_mem hl R.one_mem) 2)) hD
  have hprod' : Cong p 3 (dombRatioProduct p k) (1+(p : ℚ)*A+(p : ℚ)^2*B) := by
    convert hprod using 1 <;> (try rfl) <;> (try dsimp only [A,B]) <;> ring
  have hF : (1+2*(p : ℚ)+4*(p : ℚ)^2) ∈ R := by
    apply_rules [R.add_mem, R.mul_mem, R.pow_mem, R.one_mem, integralRat_nat]
  refine (hprod'.mul_left hF).trans ?_
  apply Cong.of_error (t := 2*B+4*A+4*(p : ℚ)*B)
  · dsimp only [A,B,L,D,harmonicKernelValue]
    ring
  · apply_rules [R.add_mem, R.mul_mem, integralRat_nat, hA', hB']

private lemma domb_previous_term_cong {p m k : ℕ} [Fact p.Prime] (hp : p = 2*m+1)
    (h5 : 5 ≤ p) (hk : k < m) :
    Cong p 4 (dombTerm (p-1) k)
      (-(p : ℚ)*inverseWeight 1 (2*k)*(1-2*(p : ℚ)*oddHarmonicDifference k +
        (p : ℚ)^2*(4*harmonicKernelValue k-6*harmonic 2 k))) := by
  let R := integralRat p
  let F : ℚ := 1+2*(p : ℚ)+4*(p : ℚ)^2
  let U := dombRatioProduct p k
  let a := inverseWeight 1 (2*k)
  let T := 1-2*(p : ℚ)*oddHarmonicDifference k + (p : ℚ)^2*(4*harmonicKernelValue k-6*harmonic 2 k)
  have ha : a ∈ R := reciprocal_pow_integral (by omega) (by omega) 1
  have hU : U ∈ R := domb_ratio_product_integral (by omega)
  have h₁ : Cong p 4 (dombTerm (p-1) k) (-(p : ℚ)*(a*(F*U))) := by
    rw [domb_previous_term_exact (by omega) (by omega)]
    convert (central_previous hp h5).mul_right (R.mul_mem ha hU) using 1 <;>
      (try dsimp only [a,F,U]) <;> ring
  have h₂ : Cong p 4 (-(p : ℚ)*(a*(F*U))) (-(p : ℚ)*a*T) := by
    convert (((domb_ratio_cong hp h5 hk).mul_left ha).mul_prime_pow 1).neg using 1 <;>
      simp only [pow_one] <;> (try dsimp only [a,F,U,T]) <;> ring
  exact h₁.trans h₂

private def oddFirstSum (m : ℕ) : ℚ := ∑ k ∈ range m, inverseWeight 1 (2*k)

private def oddSecondSum (m : ℕ) : ℚ := ∑ k ∈ range m, inverseWeight 2 (2*k)

private def oddDifferenceWeighted (m : ℕ) : ℚ :=
  ∑ k ∈ range m, oddHarmonicDifference k * inverseWeight 1 (2*k)

private lemma domb_previous_expansion {p m : ℕ} [Fact p.Prime] (hp : p = 2*m+1) (h5 : 5 ≤ p) :
    Cong p 4 (domb (p-1) : ℚ) ((central m : ℚ)^4 - 2*(p : ℚ)*oddFirstSum m +
      4*(p : ℚ)^2*oddDifferenceWeighted m - 8*(p : ℚ)^3*harmonicKernelSum m + 12*(p : ℚ)^3*oddSquareWeighted m) := by
  rw [domb_previous_split hp]
  have h := Cong.sum (s := range m) (fun k hk ↦ domb_previous_term_cong hp h5 (mem_range.mp hk))
  have hh := (Cong.refl ((central m : ℚ)^4)).add (h.mul_left (integralRat_nat 2))
  simp only [Nat.cast_ofNat] at hh
  convert hh using 1
  let C := (central m : ℚ)^4
  have hf : C - 2*(p : ℚ)*oddFirstSum m +
      4*(p : ℚ)^2*oddDifferenceWeighted m - 8*(p : ℚ)^3*harmonicKernelSum m + 12*(p : ℚ)^3*oddSquareWeighted m =
      C + (-2*(p : ℚ)*oddFirstSum m +
      4*(p : ℚ)^2*oddDifferenceWeighted m - 8*(p : ℚ)^3*harmonicKernelSum m + 12*(p : ℚ)^3*oddSquareWeighted m) := by ring
  rw [hf]
  apply congrArg (C + ·)
  simp only [oddFirstSum,oddDifferenceWeighted,harmonicKernelSum,oddSquareWeighted,
    mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  ring


private lemma odd_binomial_quotient_sum {p m : ℕ} (hp : p = 2*m+1) :
    (∑ k ∈ range m, (p.choose (2*k+1) : ℚ)/(p : ℚ)) = fermatQuotient p := by
  have hfull : (∑ k ∈ range (p+1), (p.choose k : ℚ)) = (2 : ℚ)^p := by
    exact_mod_cast Nat.sum_range_choose p
  have halt : (∑ k ∈ range (p+1), (-1 : ℚ)^k*(p.choose k : ℚ)) = 0 := by
    exact_mod_cast Int.alternating_sum_range_choose_of_ne (show p ≠ 0 by omega)
  rw [show p+1=2*(m+1) by omega, sum_pairs] at hfull halt
  rw [sum_add_distrib] at hfull
  have hsign (k : ℕ) : (-1 : ℚ)^(2*k) = 1 := by rw [pow_mul]; norm_num
  simp only [pow_succ (-1 : ℚ) (2 * _), hsign, one_mul, neg_one_mul, ← sub_eq_add_neg, sum_sub_distrib] at halt
  have hp2 : (2 : ℚ)^p = 2*(2 : ℚ)^(p-1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
  rw [hp2] at hfull
  have h := show (∑ k ∈ range (m+1), (p.choose (2*k+1) : ℚ)) = (2 : ℚ)^(p-1) by
    linarith only [hfull,halt]
  rw [sum_range_succ, ← hp, Nat.choose_self, Nat.cast_one] at h
  rw [← sum_div, fermatQuotient, eq_sub_of_add_eq h]

private lemma odd_falling_product {p k : ℕ} (hk : 2*k+1 < p) :
    (p.choose (2*k+1) : ℚ)/(p : ℚ) =
      inverseWeight 1 (2*k) * ∏ i ∈ range (2*k), (1-(p : ℚ)*inverseWeight 1 i) := by
  have hp1 : 1 ≤ p := by omega
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hchoose := congrArg (fun n : ℕ ↦ (n : ℚ)) (Nat.add_one_mul_choose_eq (p-1) (2*k))
  rw [Nat.sub_add_cancel hp1] at hchoose
  push_cast at hchoose
  have hden : ((2*k+1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hc : (p.choose (2*k+1) : ℚ)/(p : ℚ) = ((p-1).choose (2*k) : ℚ)/((2*k+1 : ℕ) : ℚ) := by
    apply (div_eq_div_iff hp0 hden).mpr
    push_cast
    linarith only [hchoose]
  have hF : (∏ i ∈ range (2*k), (1-(p : ℚ)*inverseWeight 1 i)) =
      (∏ i ∈ range (2*k), (1 + (-(p : ℚ)) / ((i+1 : ℕ) : ℚ))) := by
    refine prod_congr rfl fun i _ ↦ ?_
    simp only [inverseWeight,pow_one]
    ring
  have hf0 : ((2*k).factorial : ℚ) ≠ 0 := by positivity
  have hsign : (-1 : ℚ)^(2*k) = 1 := by rw [pow_mul]; norm_num
  rw [hc,hF,product_shift,show (1 : ℚ)+-(p : ℚ) = -((p-1 : ℕ) : ℚ) by
    rw [Nat.cast_sub hp1, Nat.cast_one]; ring, rise_neg_nat _ _ (by omega), hsign, one_mul,
    mul_div_cancel_right₀ _ hf0]
  simp only [inverseWeight,pow_one,div_eq_mul_inv,one_mul]
  ring

private lemma odd_binomial_quotient_mod {p k : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) (hk : 2*k+1 < p) :
    Cong p 3 ((p.choose (2*k+1) : ℚ)/(p : ℚ))
      (inverseWeight 1 (2*k)*(1-(p : ℚ)*harmonic 1 (2*k)+
        (p : ℚ)^2*(harmonic 1 (2*k)^2-harmonic 2 (2*k))/2)) := by
  rw [odd_falling_product hk]
  let R := integralRat p
  have hInv : inverseWeight 1 (2*k) ∈ R := reciprocal_pow_integral (by omega) hk 1
  have ha (i : ℕ) (hi : i ∈ range (2*k)) : -inverseWeight 1 i ∈ R := R.neg_mem
    (reciprocal_pow_integral (by omega) (by have := mem_range.mp hi; omega) 1)
  have h := quadratic_product h5 ha (fun _ _ ↦ R.zero_mem)
  simp only [mul_zero,add_zero,mul_neg,← sub_eq_add_neg,sum_const_zero,sum_neg_distrib,neg_sq,inverse_weight_pow] at h
  convert h.mul_left hInv using 1 <;> (try rfl) <;> simp only [harmonic,inverseWeight] <;> ring

private def oddFullPrefixWeighted (m : ℕ) : ℚ :=
  ∑ k ∈ range m, harmonic 1 (2*k) * inverseWeight 1 (2*k)

private lemma odd_binomial_harmonic {p m : ℕ} [Fact p.Prime] (hp : p = 2*m+1) (h5 : 5 ≤ p) :
    Cong p 3 (fermatQuotient p) (oddFirstSum m - (p : ℚ)*oddFullPrefixWeighted m +
      (p : ℚ)^2*oddPrefixPairWeighted m/2) := by
  have h (k : ℕ) (hk : k ∈ range m) : Cong p 3 ((p.choose (2*k+1) : ℚ)/(p : ℚ))
      (inverseWeight 1 (2*k)*(1-(p : ℚ)*harmonic 1 (2*k)+
        (p : ℚ)^2*(harmonic 1 (2*k)^2-harmonic 2 (2*k))/2)) := by
    exact odd_binomial_quotient_mod h5 (by have := mem_range.mp hk; omega)
  have hs := Cong.sum h
  rw [odd_binomial_quotient_sum hp] at hs
  convert hs using 1
  simp only [oddFirstSum,oddFullPrefixWeighted,oddPrefixPairWeighted,mul_sum,sum_div,
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  ring

private lemma odd_difference_exact (m : ℕ) :
    oddDifferenceWeighted m = 3*oddFullPrefixWeighted m - 2*(oddFirstSum m)^2 + oddSecondSum m := by
  let f (i : ℕ) := inverseWeight 1 (2*i)
  let P := orderedDouble f f m
  have hP := orderedDouble_stuffle f f m
  simp only [f,← pow_two,inverse_weight_pow] at hP
  change (oddFirstSum m)^2 = P+P+oddSecondSum m at hP
  have hD : 3*oddFullPrefixWeighted m - oddDifferenceWeighted m = 4*P+oddSecondSum m := by
    simp only [oddFullPrefixWeighted,oddDifferenceWeighted,P,orderedDouble,oddSecondSum,
      mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    have hpref : harmonic 1 (2*k) = harmonic 1 k / 2 + ∑ i ∈ range k, f i := by
      rw [harmonic_by_parity,even_weight_sum,odd_weight_sum,pow_one]
    rw [oddHarmonicDifference,harmonic_succ,hpref,← inverse_weight_pow 2]
    simp only [f,inverseWeight,pow_one]
    ring
  linear_combination -hD + 2*hP

private lemma odd_difference_mod {p m : ℕ} [Fact p.Prime] (hp : p = 2*m+1) (h5 : 5 ≤ p) :
    Cong p 3 ((p : ℚ)*oddDifferenceWeighted m)
      (3*(oddFirstSum m - fermatQuotient p) - 2*(p : ℚ)*oddFirstSum m^2 +
        (p : ℚ)*oddSecondSum m + 3/2*(p : ℚ)^2*oddPrefixPairWeighted m) := by
  let A := oddFirstSum m
  let W := oddFullPrefixWeighted m
  let Z := oddPrefixPairWeighted m
  let O₂ := oddSecondSum m
  let q := fermatQuotient p
  have h := odd_binomial_harmonic hp h5
  have hW : Cong p 3 ((p : ℚ)*W) (A-q+(p : ℚ)^2*Z/2) := by
    convert ((Cong.refl (A+(p : ℚ)^2*Z/2)).sub h).symm using 1 <;> (try dsimp only [A,W,Z,q]) <;> ring
  rw [odd_difference_exact]
  convert (hW.mul_left (integralRat_nat 3)).add (Cong.refl (-2*(p : ℚ)*A^2+(p : ℚ)*O₂)) using 1 <;>
    (try dsimp only [A,W,Z,O₂,q]) <;> ring

private lemma odd_power_sum_decomp (s m : ℕ) :
    (∑ k ∈ range m, inverseWeight s (2*k)) = harmonic s (2*m) - harmonic s m/2^s := by
  have h := harmonic_by_parity s (2*m)
  rw [even_weight_sum,odd_weight_sum] at h
  linear_combination -h

private lemma odd_first_second_mod {p m : ℕ} [Fact p.Prime] (hp : p = 2*m+1) (h5 : 5 ≤ p) :
    let q := fermatQuotient p
    let B := bernoulli (p-3)
    Cong p 3 (oddFirstSum m) (q - (p : ℚ)*q^2/2 + (p : ℚ)^2*q^3/3 - (p : ℚ)^2*B/24) ∧
      Cong p 2 (oddSecondSum m) ((p : ℚ)*B/12) := by
  dsimp only
  let R := integralRat p
  have h₂ := integralRat_inv_of_lt (p := p) (a := 2) (by omega) (by omega)
  have h₄ : (4 : ℚ)⁻¹ ∈ R := by convert R.pow_mem h₂ 2 using 1 <;> norm_num
  constructor
  · rw [oddFirstSum,odd_power_sum_decomp,← show p-1=2*m by omega,pow_one]
    convert (reciprocal_sum_full hp h5).sub ((reciprocal_sum_half hp h5).mul_div h₂) using 1 <;> ring
  · rw [oddSecondSum,odd_power_sum_decomp,← show p-1=2*m by omega]
    convert (reciprocal_squares_full hp h5).sub ((reciprocal_squares_half hp h5).mul_div h₄) using 1 <;> ring


private lemma central_midpoint_fourth {p m : ℕ} [Fact p.Prime] (hp : p = 2*m+1) (h5 : 5 ≤ p) :
    Cong p 4 ((central m : ℚ)^4)
      ((1+(p : ℚ)*fermatQuotient p)^8+(p : ℚ)^3*bernoulli (p-3)/3) := by
  let R := integralRat p
  let q := fermatQuotient p
  let B := bernoulli (p-3)
  let t := (p : ℚ)*q
  let H := harmonic 1 m
  let J := harmonic 2 m
  let K := harmonic 3 m
  have hq : q ∈ R := fermatQuotient_integral (by omega)
  have hB : B ∈ R := bernoulli_integral (by omega)
  have h₂ := integralRat_inv_of_lt (p := p) (a := 2) (by omega) (by omega)
  have h₃ := integralRat_inv_of_lt (p := p) (a := 3) (by omega) (by omega)
  have h₆ : (6 : ℚ)⁻¹ ∈ R := by convert R.mul_mem h₂ h₃ using 1 <;> norm_num
  have h₁₂ : (12 : ℚ)⁻¹ ∈ R := by convert R.mul_mem (R.pow_mem h₂ 2) h₃ using 1 <;> norm_num
  have h₃₆ : (36 : ℚ)⁻¹ ∈ R := by convert R.pow_mem h₆ 2 using 1 <;> norm_num
  have ht : t ∈ R := R.mul_mem (integralRat_nat p) hq
  have hH := reciprocal_sum_half hp h5
  have hJ := reciprocal_squares_half hp h5
  have hK := reciprocal_cubes_half hp h5
  let a := -2*q+(p : ℚ)*q^2
  have ha : a ∈ R := R.add_mem (R.mul_mem (R.neg_mem (integralRat_nat 2)) hq)
    (R.mul_mem (integralRat_nat p) (R.pow_mem hq 2))
  have hA : Cong p 2 H a := (hH.descend (by omega)).trans (by
    have hI : -2/3*q^3-7/12*B ∈ R := R.sub_mem
      (R.mul_mem (R.mul_mem (R.neg_mem (integralRat_nat 2)) h₃) (R.pow_mem hq 3))
      (R.mul_mem (R.mul_mem (integralRat_nat 7) h₁₂) hB)
    convert (Cong.refl a).add (Cong.prime_multiple (n := 2) hI) using 1 <;>
      (try dsimp only [a,q,B]) <;> ring)
  have hHSq : Cong p 2 (H^2) (4*q^2-4*(p : ℚ)*q^3) := (hA.pow ha 2).trans
    (Cong.of_error (t := q^4) (by dsimp only [a]; ring) (R.pow_mem hq 4))
  have hHC : Cong p 1 (H^3) ((-2*q)^3) :=
    (reciprocal_sum_half_mod hp h5).pow (R.mul_mem (R.neg_mem (integralRat_nat 2)) hq) 3
  have hHJ : Cong p 1 (H*J) 0 := by
    simpa only [mul_zero] using (reciprocal_squares_half_mod hp h5).mul_left
      (harmonic_integral (p := p) (n := m) (by omega) 1)
  have hH1 := (hH.mul_left (R.neg_mem (integralRat_nat 2))).mul_prime_pow 1
  have hH2 := ((hHSq.mul_left (integralRat_nat 2)).sub hJ).mul_prime_pow 2
  have hCK : (-2/3 : ℚ) ∈ R := R.mul_mem (R.neg_mem (integralRat_nat 2)) h₃
  have hCH : (4/3 : ℚ) ∈ R := R.mul_mem (integralRat_nat 4) h₃
  have hH3 := (((hK.mul_left hCK).add (hHJ.mul_left (integralRat_nat 2))).sub (hHC.mul_left hCH)).mul_prime_pow 3
  have hs : Cong p 4 ((central m : ℚ)^2)
      (1+4*(p : ℚ)*q+6*(p : ℚ)^2*q^2+4*(p : ℚ)^3*q^3+(p : ℚ)^3*B/6) := by
    refine (central_midpoint_square hp h5).trans ?_
    convert (((Cong.refl (1 : ℚ)).add hH1).add hH2).add hH3 using 1 <;>
      simp only [pow_one] <;> (try dsimp only [H,J,K,q,B]) <;> ring
  have hs' : Cong p 4 ((central m : ℚ)^2) ((1+t)^4+(p : ℚ)^3*B/6) := hs.trans
    (Cong.of_error (t := -q^4) (by dsimp only [t]; ring) (R.neg_mem (R.pow_mem hq 4)))
  have hSI : (1+t)^4+(p : ℚ)^3*B/6 ∈ R :=
    R.add_mem (R.pow_mem (R.add_mem R.one_mem ht) 4)
      (R.mul_mem (R.mul_mem (R.pow_mem (integralRat_nat p) 3) hB) h₆)
  have main := hs'.pow hSI 2
  rw [← pow_mul] at main
  refine main.trans ?_
  apply Cong.of_error (t := B*q/3*(4+6*t+4*t^2+t^3)+(p : ℚ)^2*B^2/36)
  · dsimp only [t,q,B]
    ring
  · simp only [div_eq_mul_inv]
    apply_rules [R.add_mem,R.mul_mem,R.pow_mem,integralRat_nat,hB,hq,ht,h₃,h₃₆]

private lemma domb_previous_reduced {p m : ℕ} [Fact p.Prime] (hp : p = 2*m+1) (h5 : 5 ≤ p) :
    Cong p 4 (domb (p-1) : ℚ)
      ((central m : ℚ)^4+10*(p : ℚ)*oddFirstSum m-12*(p : ℚ)*fermatQuotient p-
        8*(p : ℚ)^2*oddFirstSum m^2+4*(p : ℚ)^2*oddSecondSum m+
        (p : ℚ)^3*(6*oddPrefixPairWeighted m-8*harmonicKernelSum m+12*oddSquareWeighted m)) := by
  refine (domb_previous_expansion hp h5).trans ?_
  have h := ((odd_difference_mod hp h5).mul_left (integralRat_nat 4)).mul_prime_pow 1
  convert h.add (Cong.refl ((central m : ℚ)^4-2*(p : ℚ)*oddFirstSum m-
    8*(p : ℚ)^3*harmonicKernelSum m+12*(p : ℚ)^3*oddSquareWeighted m)) using 1 <;>
    simp only [pow_one] <;> ring

private lemma domb_prime_sub_one {p m : ℕ} [Fact p.Prime]
    (hp : p = 2 * m + 1) (h5 : 5 ≤ p) :
    Cong p 4 (domb (p - 1) : ℚ) (64 ^ (p - 1) - (p : ℚ) ^ 3 * bernoulli (p - 3) / 6) := by
  let R := integralRat p
  let q := fermatQuotient p
  let B := bernoulli (p-3)
  let t := (p : ℚ)*q
  let A := oddFirstSum m
  let O₂ := oddSecondSum m
  have hq : q ∈ R := fermatQuotient_integral (by omega)
  have hB : B ∈ R := bernoulli_integral (by omega)
  have ht : t ∈ R := R.mul_mem (integralRat_nat p) hq
  have h₂ := integralRat_inv_of_lt (p := p) (a := 2) (by omega) (by omega)
  have h₃ := integralRat_inv_of_lt (p := p) (a := 3) (by omega) (by omega)
  have h₄ : (4 : ℚ)⁻¹ ∈ R := by convert R.pow_mem h₂ 2 using 1 <;> norm_num
  have h₂₄ : (24 : ℚ)⁻¹ ∈ R := by convert R.mul_mem (R.pow_mem h₂ 3) h₃ using 1 <;> norm_num
  have h := odd_first_second_mod hp h5
  have hA : Cong p 3 A (q-(p : ℚ)*q^2/2+(p : ℚ)^2*q^3/3-(p : ℚ)^2*B/24) := h.1
  have hO : Cong p 2 O₂ ((p : ℚ)*B/12) := h.2
  let a := q-(p : ℚ)*q^2/2
  have ha : a ∈ R := R.sub_mem hq (R.mul_mem (R.mul_mem (integralRat_nat p) (R.pow_mem hq 2)) h₂)
  have ha₂ : Cong p 2 A a := (hA.descend (by omega)).trans (by
    have hI : q^3/3-B/24 ∈ R := R.sub_mem (R.mul_mem (R.pow_mem hq 3) h₃) (R.mul_mem hB h₂₄)
    convert (Cong.refl a).add (Cong.prime_multiple (n := 2) hI) using 1 <;>
      (try dsimp only [a]) <;> ring)
  have hSq : Cong p 2 (A^2) (q^2-(p : ℚ)*q^3) := (ha₂.pow ha 2).trans
    (Cong.of_error (t := q^4/4) (by dsimp only [a]; ring) (R.mul_mem (R.pow_mem hq 4) h₄))
  have hF := central_midpoint_fourth hp h5
  obtain ⟨hX,hG,hZ⟩ := weighted_harmonic_evaluations hp h5
  have hWeight := (((hZ.mul_left (integralRat_nat 6)).sub (hX.mul_left (integralRat_nat 8))).add
    (hG.mul_left (integralRat_nat 12))).mul_prime_pow 3
  have hFirst := (hA.mul_left (integralRat_nat 10)).mul_prime_pow 1
  have hSecond := (hSq.mul_left (integralRat_nat 8)).mul_prime_pow 2
  have hOdd := (hO.mul_left (integralRat_nat 4)).mul_prime_pow 2
  have hD : Cong p 4 (domb (p-1) : ℚ) ((1+t)^8-2*t-13*t^2-36*t^3-(p : ℚ)^3*B/6) := by
    refine (domb_previous_reduced hp h5).trans ?_
    have hSum := (((hF.add hFirst).sub (Cong.refl (12*(p : ℚ)*q))).sub hSecond).add hOdd
    convert hSum.add hWeight using 1 <;> simp only [pow_one] <;> (try dsimp only [A,O₂,t,q,B]) <;> ring
  have h64 : (64 : ℚ)^(p-1) = (1+t)^6 := by
    rw [show (1+t) = 1+(p : ℚ)*fermatQuotient p by rfl, ← fermatQuotient_eq, ← pow_mul, mul_comm (p-1), pow_mul]
    norm_num
  rw [h64]
  refine hD.trans ?_
  apply Cong.of_error (t := q^4*(t^4+8*t^3+27*t^2+50*t+55))
  · dsimp only [t,q,B]
    ring
  · apply_rules [R.add_mem,R.mul_mem,R.pow_mem,integralRat_nat,hq,ht]


private def legendreProduct (p k : ℕ) : ℚ :=
  ∏ i ∈ range k, (1 - (p : ℚ) ^ 2 / ((i + 1 : ℕ) : ℚ) ^ 2)

private lemma prime_legendre_product {p k : ℕ} [Fact p.Prime] (hk : k < p) :
    legendreWeight p k = (p : ℚ) / ((p : ℚ) - k) * (-1) ^ k * legendreProduct p k := by
  have hp1 : 1 ≤ p := (Fact.out : Nat.Prime p).one_lt.le
  have hP :
      legendreProduct p k = (-1 : ℚ) ^ k * (((p - 1).choose k : ℚ) * (p + k).choose k) := by
    have hm : (∏ i ∈ range k, (1 - (p : ℚ) / ((i + 1 : ℕ) : ℚ))) =
        (-1 : ℚ) ^ k * ((p - 1).choose k : ℚ) := by
      simp_rw [sub_eq_add_neg, ← neg_div]
      rw [product_shift, show 1 + -(p : ℚ) = -((p - 1 : ℕ) : ℚ) by rw [Nat.cast_sub hp1]; push_cast; ring,
        rise_neg_nat _ k (by omega), mul_div_cancel_right₀ _ (by positivity)]
    unfold legendreProduct
    calc
      _ = ∏ i ∈ range k, ((1 - (p : ℚ) / ((i + 1 : ℕ) : ℚ)) *
          (1 + (p : ℚ) / ((i + 1 : ℕ) : ℚ))) := by
        refine prod_congr rfl fun i _ ↦ ?_
        have hi : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp [hi]
        <;> ring
      _ = _ := by rw [prod_mul_distrib, hm, product_choose_add]; ring
  have hT := choose_cast_top (p - 1) k
  rw [Nat.sub_add_cancel hp1, Nat.cast_sub hp1, Nat.cast_one, sub_add_cancel] at hT
  have hpk : (p : ℚ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk.ne')
  have hp0 := prime_cast_ne_zero (p := p)
  have hC : (p.choose k : ℚ) = (p : ℚ) / ((p : ℚ) - k) * ((p - 1).choose k : ℚ) := by
    field_simp [hp0, hpk] at hT ⊢
    linear_combination -hT
  have hs : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [legendreWeight, hC, hP]
  calc
    _ = (p : ℚ) / ((p : ℚ) - k) * ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) *
        (((p - 1).choose k : ℚ) * (p + k).choose k) := by rw [hs, mul_one]; ring
    _ = _ := by ring

private lemma legendre_product_succ (p k : ℕ) :
    legendreProduct p (k + 1) =
      legendreProduct p k * (1 - (p : ℚ) ^ 2 / ((k + 1 : ℕ) : ℚ) ^ 2) := by
  simp only [legendreProduct, prod_range_succ]

private lemma legendre_prime_difference {p k : ℕ} [Fact p.Prime] (hk : 0 < k) (hkp : k < p) :
    legendreWeight (p - 1) k - legendreWeight p k =
      2 * (p : ℚ) / (k : ℚ) * (-1) ^ k * legendreProduct p (k - 1) := by
  have hp1 : 1 ≤ p := by omega
  have h := legendre_top (p - 1) k
  rw [Nat.sub_add_cancel hp1, Nat.cast_sub hp1, Nat.cast_one, sub_add_cancel] at h
  have hprod : legendreProduct p k = legendreProduct p (k - 1) * (1 - (p : ℚ) ^ 2 / (k : ℚ) ^ 2) := by
    have h := legendre_product_succ p (k - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
  rw [h, prime_legendre_product hkp, hprod]
  have hpk : (p : ℚ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkp.ne')
  have hpadd : (p : ℚ) + k ≠ 0 := by positivity
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp [hpk, hpadd, hk0]
  <;> ring

private lemma product_order_two {p : ℕ} [Fact p.Prime] {ι : Type*} {s : Finset ι}
    {a : ι → ℚ} (ha : ∀ j ∈ s, a j ∈ integralRat p) :
    Cong p 4 (∏ j ∈ s, (1 + (p : ℚ) ^ 2 * a j)) (1 + (p : ℚ) ^ 2 * ∑ j ∈ s, a j) := by
  classical
  let R := integralRat p
  induction s using Finset.induction_on with
  | empty => simp [Cong.refl]
  | insert i s his ih =>
    have hi := ha i (mem_insert_self _ _)
    have hs : ∀ j ∈ s, a j ∈ R := fun j hj ↦ ha j (mem_insert_of_mem hj)
    have hI : 1 + (p : ℚ) ^ 2 * a i ∈ R :=
      R.add_mem R.one_mem (R.mul_mem (R.pow_mem (integralRat_nat p) 2) hi)
    rw [prod_insert his, sum_insert his]
    refine ((ih hs).mul_left hI).trans ?_
    exact Cong.of_error (t := a i * (∑ j ∈ s, a j)) (by ring) (R.mul_mem hi (R.sum_mem hs))

private def dombSummand (n k : ℕ) : ℚ :=
  legendreWeight n k * 8 ^ (n - k) * (-1) ^ k * franel k

private lemma domb_split_zero (n : ℕ) :
    (domb n : ℚ) = 8 ^ n + ∑ k ∈ Icc 1 n, dombSummand n k := by
  have h : (∑ k ∈ range (n + 1), dombSummand n k) =
      (∑ k ∈ range 1, dombSummand n k) + ∑ k ∈ Ico 1 (n + 1), dombSummand n k :=
    (sum_range_add_sum_Ico _ (show 1 ≤ n + 1 by omega)).symm
  have hs : Icc 1 n = Ico 1 (n + 1) := by
    ext i
    simp only [mem_Icc, mem_Ico]
    omega
  rw [domb_transform, hs]
  change (∑ k ∈ range (n + 1), dombSummand n k) = _
  rw [h]
  simp [dombSummand, legendreWeight, franel]

private lemma domb_difference_exact {p m : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1) :
    8 * domb (p - 1) - domb p - (central p : ℚ) * franel p =
      2 * (p : ℚ) * 8 ^ p *
        (∑ k ∈ Icc 1 (p - 1), ((franel k : ℚ) / (k * 8 ^ k)) * legendreProduct p (k - 1)) := by
  let I := Icc 1 (p - 1)
  let S (k : ℕ) : ℚ := (8 : ℚ) ^ (p - k) * (-1) ^ k * franel k
  have hp1 : 1 ≤ p := by omega
  have h₀ : 8 * (8 : ℚ) ^ (p - 1) = 8 ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel hp1]
  have hleft : 8 * (domb (p - 1) : ℚ) = 8 ^ p + ∑ k ∈ I, legendreWeight (p - 1) k * S k := by
    rw [domb_split_zero, mul_add, h₀, mul_sum]
    congr 1
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn := (mem_Icc.mp hk).2
    unfold dombSummand S
    rw [show p - k = p - 1 - k + 1 by omega, pow_succ']
    ring
  have hright : (domb p : ℚ) = 8 ^ p + (-(central p : ℚ) * franel p + ∑ k ∈ I, legendreWeight p k * S k) := by
    have hi : Icc 1 p = insert p I := by
      ext k
      dsimp only [I]
      simp only [mem_Icc, mem_insert]
      omega
    have hni : p ∉ I := by simp [I, show ¬p ≤ p - 1 by omega]
    have hsign : (-1 : ℚ) ^ p = -1 := by
      have ho : Odd p := ⟨m, by omega⟩
      exact ho.neg_one_pow
    rw [domb_split_zero, hi, sum_insert hni]
    simp only [dombSummand, legendreWeight, Nat.choose_self, Nat.cast_one, Nat.sub_self,
      pow_zero, mul_one, one_mul, hsign, mul_neg_one, neg_mul]
    rw [central, two_mul]
    congr 2
    refine sum_congr rfl fun k _ ↦ ?_
    unfold S
    ring
  change 8 * (domb (p - 1) : ℚ) - (domb p : ℚ) - (central p : ℚ) * franel p = _
  rw [hleft, hright]
  have hdiff : (8 : ℚ) ^ p + (∑ k ∈ I, legendreWeight (p - 1) k * S k) -
      (8 ^ p + (-(central p : ℚ) * franel p + ∑ k ∈ I, legendreWeight p k * S k)) -
      (central p : ℚ) * franel p =
      (∑ k ∈ I, legendreWeight (p - 1) k * S k) - ∑ k ∈ I, legendreWeight p k * S k := by ring
  rw [hdiff, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hka : 0 < k := (mem_Icc.mp hk).1
  have hkp : k < p := by have := (mem_Icc.mp hk).2; omega
  rw [← sub_mul, legendre_prime_difference hka hkp]
  unfold S
  have hpow : (8 : ℚ) ^ (p - k) = 8 ^ p / 8 ^ k := by
    rw [show (8 : ℚ)^p = 8 ^ (p - k) * 8 ^ k by rw [← pow_add, Nat.sub_add_cancel (by omega : k ≤ p)],
      mul_div_cancel_right₀ _ (by positivity)]
  have hsign : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [hpow]
  have he : (2 * (p : ℚ) / (k : ℚ) * (-1) ^ k * legendreProduct p (k - 1)) *
      (8 ^ p / 8 ^ k * (-1) ^ k * franel k) =
      (2 * (p : ℚ) / k * (8 ^ p / 8 ^ k) * franel k * legendreProduct p (k - 1)) *
        ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) := by ring
  rw [he, hsign, mul_one]
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast hka.ne'
  field_simp [hk0]
  <;> ring

private lemma domb_difference {p m : ℕ} [Fact p.Prime]
    (hp : p = 2 * m + 1) (h7 : 7 ≤ p) :
    Cong p 4 (2 * (p : ℚ) * 8 ^ p * secondSum p)
      (8 * domb (p - 1) - domb p - (central p : ℚ) * franel p + 16 * (p : ℚ) ^ 3 * secondWeight p) := by
  let R := integralRat p
  let w (k : ℕ) : ℚ := (franel k : ℚ) / (k * 8 ^ k)
  let I := Icc 1 (p - 1)
  let E : ℚ := 8 * domb (p - 1) - domb p - (central p : ℚ) * franel p
  have h2i : (2 : ℚ)⁻¹ ∈ R := integralRat_inv_of_lt (a := 2) (by omega) (by omega)
  have h8i : (8 : ℚ)⁻¹ ∈ R := by convert R.pow_mem h2i 3 using 1 <;> norm_num
  have hw (k : ℕ) (hk : k ∈ I) : w k ∈ R := by
    have hk' := mem_Icc.mp hk
    have hki : (k : ℚ)⁻¹ ∈ R := integralRat_inv_of_lt (by omega) (by omega)
    dsimp only [w]
    rw [div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
    exact R.mul_mem (R.mul_mem (integralRat_nat _) hki) (R.pow_mem h8i _)
  have hh (k : ℕ) (hk : k ∈ I) : harmonic 2 (k - 1) ∈ R := by
    have hk' := mem_Icc.mp hk
    apply R.sum_mem
    intro j hj
    have hj' := mem_range.mp hj
    rw [one_div, ← inv_pow]
    exact R.pow_mem (integralRat_inv_of_lt (by omega) (by omega)) _
  have hProd (k : ℕ) (hk : k ∈ I) :
      Cong p 4 (legendreProduct p (k - 1)) (1 - (p : ℚ) ^ 2 * harmonic 2 (k - 1)) := by
    have hk' := mem_Icc.mp hk
    have h := product_order_two (p := p) (s := range (k - 1))
      (a := fun j ↦ -(1 / ((j + 1 : ℕ) : ℚ) ^ 2)) (fun j hj ↦ by
        have hj' := mem_range.mp hj
        rw [one_div, ← inv_pow]
        exact R.neg_mem (R.pow_mem (integralRat_inv_of_lt (by omega) (by omega)) _))
    convert h using 1
    · unfold legendreProduct
      exact prod_congr rfl fun _ _ ↦ by ring
    · rw [harmonic, sum_neg_distrib]
      ring
  have hSum : Cong p 4 (∑ k ∈ I, w k * legendreProduct p (k - 1))
      (secondSum p - (p : ℚ) ^ 2 * secondWeight p) := by
    have h := Cong.sum (fun k hk ↦ (hProd k hk).mul_left (hw k hk))
    convert h using 1
    simp only [secondSum, secondWeight, w, I, mul_sub, mul_one, sum_sub_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun k _ ↦ by ring
  have hc : Cong p 4 E (2 * (p : ℚ) * 8 ^ p * (secondSum p - (p : ℚ) ^ 2 * secondWeight p)) := by
    dsimp only [E]
    rw [domb_difference_exact hp]
    have hi : (2 : ℚ) * 8 ^ p ∈ R :=
      R.mul_mem (integralRat_nat 2) (R.pow_mem (integralRat_nat 8) p)
    convert ((hSum.mul_left hi).mul_prime_pow 1).descend (m := 4) (by omega) using 1 <;>
      simp only [pow_one, w, I] <;> ring
  have hW : secondWeight p ∈ R :=
    R.sum_mem (fun k hk ↦ R.mul_mem (hw k hk) (hh k hk))
  have h8 : Cong p 1 ((8 : ℚ) ^ p) 8 := by
    have h := ((fermat_rat (p := p) (a := 2) (by omega) (by omega)).pow R.one_mem 3).mul_left
      (integralRat_nat 8)
    simp only [one_pow, mul_one] at h
    have hpow : (8 : ℚ) ^ p = 8 * (((2 : ℚ) ^ (p - 1)) ^ 3) := by
      rw [← pow_mul, mul_comm (p - 1), pow_mul]
      have hp1 : 1 ≤ p := by omega
      norm_num
      rw [← pow_succ', Nat.sub_add_cancel hp1]
    rw [hpow]
    exact h
  have hC : Cong p 4 (2 * (p : ℚ) ^ 3 * 8 ^ p * secondWeight p)
      (16 * (p : ℚ) ^ 3 * secondWeight p) := by
    convert (((h8.mul_right hW).mul_left (integralRat_nat 2)).mul_prime_pow 3) using 1 <;> ring
  refine Cong.trans ?_ ((Cong.refl E).add hC)
  convert hc.symm.add (Cong.refl (2 * (p : ℚ) ^ 3 * 8 ^ p * secondWeight p)) using 1 <;> ring

private lemma second_congruence {p m : ℕ} [Fact p.Prime] (hp : p = 2 * m + 1) (h7 : 7 ≤ p) :
    Cong p 3 (secondSum p)
      (3 * fermatQuotient p - 3 / 2 * p * fermatQuotient p ^ 2 +
        (p : ℚ) ^ 2 * fermatQuotient p ^ 3) := by
  let R := integralRat p
  let q := fermatQuotient p
  let B := bernoulli (p - 3)
  let t : ℚ := (p : ℚ) * q
  let F : ℚ := 3 * q - 3 / 2 * p * q ^ 2 + (p : ℚ) ^ 2 * q ^ 3
  let E : ℚ := 8 * ((1 + t) ^ 6 - 1) - 72 * t ^ 3 + 2 / 3 * (p : ℚ) ^ 6 * B ^ 2
  have hpq0 := prime_cast_ne_zero (p := p)
  have h5 : 5 ≤ p := by omega
  have hpI : (p : ℚ) ∈ R := integralRat_nat p
  have hB : B ∈ R := bernoulli_integral (by omega)
  have hq : q ∈ R := by
    have h := fermat_rat (p := p) (a := 2) (by omega) (by omega)
    simpa only [Cong, pow_one, q, fermatQuotient, Nat.cast_ofNat, R] using h
  have hu : (2 : ℚ) ^ (p - 1) = 1 + t := by
    dsimp only [t, q, fermatQuotient]
    field_simp
    <;> ring
  have h64 : (64 : ℚ) ^ (p - 1) = (1 + t) ^ 6 := by
    rw [← hu, ← pow_mul, mul_comm (p - 1), pow_mul]
    norm_num
  have h8 : (8 : ℚ) ^ p = 8 * (1 + t) ^ 3 := by
    calc
      (8 : ℚ) ^ p = (8 : ℚ) ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
      _ = _ := by
        rw [pow_succ, ← hu, ← pow_mul, mul_comm (p - 1), pow_mul]
        norm_num [mul_comm]
  have h3i : (3 : ℚ)⁻¹ ∈ R :=
    integralRat_inv_of_lt (p := p) (a := 3) (by omega) (by omega)
  have hcentI : 2 - 4 / 3 * (p : ℚ) ^ 3 * B ∈ R := by
    exact R.sub_mem (integralRat_nat 2)
      (R.mul_mem (R.mul_mem (R.mul_mem (integralRat_nat 4) h3i) (R.pow_mem hpI 3)) hB)
  have hprod := (central_prime hp h5).mul (franel_prime hp h5) hcentI (integralRat_nat _)
  have hdomb := ((domb_prime_sub_one hp h5).mul_left (integralRat_nat 8)).sub (domb_prime hp h5)
  have hw := ((second_weight_mod hp h7).mul_prime_pow 3).mul_left (integralRat_nat 16)
  have hE : Cong p 4 (2 * (p : ℚ) * 8 ^ p * secondSum p) E := by
    apply (domb_difference hp h7).trans
    convert ((hdomb.sub hprod).add hw) using 1 <;>
      (try push_cast) <;> (try dsimp only [E, t, q, B]) <;> (try rw [h64]) <;>
      (try dsimp only [t, q]) <;> ring
  have htI : t ∈ R := R.mul_mem hpI hq
  have hF : Cong p 4 (2 * (p : ℚ) * 8 ^ p * F) E := by
    apply Cong.of_error (t := 8 * q ^ 4 * (t ^ 2 - 3 * t - 12) - 2 / 3 * (p : ℚ) ^ 2 * B ^ 2)
    · rw [h8]
      dsimp only [E, F, t]
      ring
    · exact R.sub_mem
        (R.mul_mem (R.mul_mem (integralRat_nat 8) (R.pow_mem hq 4))
          (R.sub_mem (R.sub_mem (R.pow_mem htI 2) (R.mul_mem (integralRat_nat 3) htI))
            (integralRat_nat 12)))
        (R.mul_mem (R.mul_mem (R.mul_mem (integralRat_nat 2) h3i) (R.pow_mem hpI 2)) (R.pow_mem hB 2))
  let d : ℚ := 2 * 8 ^ p
  have hd : Cong p 3 (d * secondSum p) (d * F) := by
    apply Cong.of_mul_prime_pow (h := 1)
    convert hE.trans hF.symm using 1 <;> dsimp only [d] <;> rw [pow_one] <;> ring
  have h2i : (2 : ℚ)⁻¹ ∈ R :=
    integralRat_inv_of_lt (p := p) (a := 2) (by omega) (by omega)
  have h8i : (8 : ℚ)⁻¹ ∈ R := by
    convert R.pow_mem h2i 3 using 1 <;> norm_num
  have hdi : d⁻¹ ∈ R := by
    have hd0 : d ≠ 0 := by dsimp [d]; positivity
    have he : d⁻¹ = (2 : ℚ)⁻¹ * ((8 : ℚ)⁻¹) ^ p := by
      dsimp only [d]
      rw [inv_pow]
      field_simp
    rw [he]
    exact R.mul_mem h2i (R.pow_mem h8i p)
  have hd0 : d ≠ 0 := by dsimp [d]; positivity
  simpa only [mul_div_cancel_left₀ _ hd0, F, q] using hd.mul_div hdi

private lemma small_primes (p : ℕ) (hp : p = 3 ∨ p = 5) (hprime : p.Prime) :
    letI : Fact p.Prime := ⟨hprime⟩
    Cong p 3 (firstSum p) (-(p : ℚ) ^ 2 * bernoulli (p - 3)) ∧
      Cong p 3 (secondSum p)
        (3 * fermatQuotient p - 3 / 2 * p * fermatQuotient p ^ 2 +
          (p : ℚ) ^ 2 * fermatQuotient p ^ 3) := by
  rcases hp with rfl | rfl
  · letI : Fact (Nat.Prime 3) := ⟨hprime⟩
    constructor <;>
      (unfold Cong
       change Rat.padicValuation 3 _ ≤ 1
       rw [Rat.padicValuation_le_one_iff]
       decide +kernel)
  · letI : Fact (Nat.Prime 5) := ⟨hprime⟩
    constructor <;>
      (unfold Cong
       change Rat.padicValuation 5 _ ≤ 1
       rw [Rat.padicValuation_le_one_iff]
       decide +kernel)

end OMA.FranelCongruences

open OMA.FranelCongruences in
theorem OMA.rootSolution_mo_343847 : type_of% @OMA.S_mo_343847.main := by
  intro p hp hodd
  letI : Fact p.Prime := ⟨hp⟩
  have hs : p = 3 ∨ p = 5 ∨ 7 ≤ p := by
    have := hp.two_le
    obtain ⟨m, hm⟩ := hodd
    omega
  rcases hs with h3 | h5 | h7
  · obtain ⟨h₁, h₂⟩ := small_primes p (Or.inl h3) hp
    exact ⟨(congr_iff _ _).mp h₁, (congr_iff _ _).mp h₂⟩
  · obtain ⟨h₁, h₂⟩ := small_primes p (Or.inr h5) hp
    exact ⟨(congr_iff _ _).mp h₁, (congr_iff _ _).mp h₂⟩
  · obtain ⟨m, hm⟩ := hodd
    have hpm : p = 2 * m + 1 := by omega
    exact ⟨(congr_iff _ _).mp (first_congruence hpm (by omega)),
      (congr_iff _ _).mp (second_congruence hpm h7)⟩

-- Step proof (proverF2r for @YevhenDiachenko0): conjunct 2 of the copied root theorem, used for p >= 7.
theorem OMA.solution : OMA.R_mo_343847_R1.H2 := fun p hp hodd _ _ =>
  (OMA.rootSolution_mo_343847 p hp hodd).2

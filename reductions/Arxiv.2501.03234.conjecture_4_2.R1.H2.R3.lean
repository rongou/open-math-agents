import OMAReductions.R_Arxiv_2501_03234_conjecture_4_2_R1

/-!
For prime p, write F(a,p) for the sum of the alternating floor signs in row a.
The first 224 odd rows contribute more than 17p/5 once p is at least 100000.
This settles every prime for which the remaining rows contribute at least −7p/5.

For the other primes, remove two families of rows exactly. If a and d are
proper divisors with ad = 2p − 1, then 2F(a,p) = d − a and the paired rows
cancel. If ad = 2p + 1, then 2F(a,p) = a + d − 4, so summing these rows
gives the explicit contribution ∑ (a − 2). The two remaining estimates
distinguish the cases in which 2p + 1 is prime or composite.

The conversion to floor rows, the reflection identity and the Euclid step
come from Sebastian Bachmaier’s second reduction of Conjecture 1.1, PR 6138.
-/

open Finset

namespace OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R3

/-- When 2p + 1 is prime, only the divisors of 2p − 1 need to be removed. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 ≤ p → (2 * p + 1).Prime →
    let row (a : ℕ) := ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)
    let s := (Ico 3 p).filter Odd
    5 * (∑ k ∈ Ico 224 (p / 2), row (2 * k + 1)) < -(7 * (p : ℤ)) →
      (p : ℤ) + 1 < ∑ a ∈ s.filter (fun a => ¬ a ∣ 2 * p - 1), row a

/-- When 2p + 1 is composite, its proper divisors supply a known positive sum. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 ≤ p → ¬ (2 * p + 1).Prime →
    let row (a : ℕ) := ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p)
    let s := (Ico 3 p).filter Odd
    5 * (∑ k ∈ Ico 224 (p / 2), row (2 * k + 1)) < -(7 * (p : ℤ)) →
      (p : ℤ) + 1 < (∑ a ∈ s.filter (· ∣ 2 * p + 1), ((a : ℤ) - 2)) +
        ∑ a ∈ s.filter (fun a => ¬ a ∣ 2 * p - 1 ∧ ¬ a ∣ 2 * p + 1), row a

lemma floor_eq (h j k : ℕ) : ⌊((h * j : ℚ)) / k⌋₊ = h * j / k := by
  rw [← Nat.cast_mul, Nat.floor_div_eq_div]

lemma refl_gen (b h j : ℕ) (hb : 0 < b) (hnd : ¬ b ∣ h * j) (hh : h ≤ b) :
    (b - h) * j / b + h * j / b + 1 = j := by
  have hr : 0 < h * j % b := Nat.pos_of_ne_zero (fun h' => hnd (Nat.dvd_of_mod_eq_zero h'))
  have e1 := Nat.div_add_mod (h * j) b
  have e2 := Nat.div_add_mod ((b - h) * j) b
  have hr1 := Nat.mod_lt (h * j) hb
  have hr2 := Nat.mod_lt ((b - h) * j) hb
  have hsum : (b - h) * j + h * j = b * j := by rw [← add_mul, Nat.sub_add_cancel hh]
  set q1 := h * j / b
  set q2 := (b - h) * j / b
  set r1 := h * j % b
  set r2 := (b - h) * j % b
  have key : b * (q1 + q2) + (r1 + r2) = b * j := by rw [← hsum, ← e1, ← e2]; ring
  have hlt : q1 + q2 < j := by
    by_contra hc; rw [not_lt] at hc
    have : b * j ≤ b * (q1 + q2) := Nat.mul_le_mul_left b hc
    omega
  have hgt : j < q1 + q2 + 2 := by
    by_contra hc; rw [not_lt] at hc
    have : b * (q1 + q2 + 2) ≤ b * j := Nat.mul_le_mul_left b hc
    nlinarith
  omega

lemma S_eq (p : ℕ) (hp : p.Prime) :
    Arxiv.«2501.03234».S p = ∑ a ∈ Ico 1 p, ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) := by
  unfold Arxiv.«2501.03234».S Arxiv.«2501.03234».S'
  have hr : ∀ g : ℕ → ℤ, ∑ h ∈ Ico 1 p, g h = ∑ h ∈ Ico 1 p, g (p - h) := by
    intro g
    rw [Finset.sum_Ico_reflect g 1 (by omega)]
    congr 1
    ext x; simp only [mem_Ico]; omega
  rw [hr]
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro j hj
  simp only [mem_Ico] at hh hj
  rw [floor_eq]
  have hnd : ¬ p ∣ h * j := by
    intro hd
    rcases hp.dvd_mul.mp hd with hh' | hj'
    · exact (not_le_of_gt hh.2) (Nat.le_of_dvd hh.1 hh')
    · exact (not_le_of_gt hj.2) (Nat.le_of_dvd hj.1 hj')
  have := refl_gen p h j hp.pos hnd hh.2.le
  have e : j + 1 + (p - h) * j / p = h * j / p + 2 * ((p - h) * j / p + 1) := by omega
  rw [e, pow_add, pow_mul]
  simp

lemma neg_one_pow_eq (n : ℕ) : (-1 : ℤ) ^ n = 1 + 2 * ∑ m ∈ Ico 1 (n + 1), (-1 : ℤ) ^ m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega), pow_succ]
    linear_combination ih

lemma card_filter_eq (p a m : ℕ) (hp : 0 < p) (ha : 0 < a) (hm1 : 1 ≤ m) (hma : m < a) :
    (((Ico 1 p).filter (fun j => m * p ≤ a * j)).card : ℤ) = ((p : ℤ) - 1) - ((m * p - 1) / a : ℕ) := by
  have hmp : 1 ≤ m * p := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlt : (m * p - 1) / a < p := by
    rw [Nat.div_lt_iff_lt_mul ha]
    have : m * p ≤ (a - 1) * p := Nat.mul_le_mul_right p (by omega)
    have h2 : (a - 1) * p + p = p * a := by
      cases a with
      | zero => omega
      | succ a => simp only [Nat.add_sub_cancel]; ring
    omega
  have hf : (Ico 1 p).filter (fun j => m * p ≤ a * j) = Ico ((m * p - 1) / a + 1) p := by
    ext j
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨?_, h2⟩
      have : (m * p - 1) / a < j := by
        rw [Nat.div_lt_iff_lt_mul ha, mul_comm j a]; omega
      omega
    · rintro ⟨h1, h2⟩
      have : (m * p - 1) / a < j := by omega
      rw [Nat.div_lt_iff_lt_mul ha, mul_comm j a] at this
      exact ⟨⟨le_trans (Nat.le_add_left 1 _) h1, h2⟩, by omega⟩
  rw [hf, Nat.card_Ico]
  push_cast [Nat.cast_sub (show (m * p - 1) / a + 1 ≤ p by omega)]
  ring

lemma inner_eq (p a : ℕ) (hp : 0 < p) (ha : 0 < a) :
    ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) =
      ((p : ℤ) - 1) * (-1) ^ (a - 1) - 2 * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m * p - 1) / a : ℕ) := by
  have step : ∀ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) =
      1 + 2 * ∑ m ∈ Ico 1 a, (if m * p ≤ a * j then (-1 : ℤ) ^ m else 0) := by
    intro j hj
    simp only [mem_Ico] at hj
    have hlt : a * j / p < a := by
      rw [Nat.div_lt_iff_lt_mul hp]; exact Nat.mul_lt_mul_of_pos_left hj.2 ha
    have hs : (Ico 1 a).filter (fun m => m * p ≤ a * j) = Ico 1 (a * j / p + 1) := by
      ext m
      simp only [mem_filter, mem_Ico]
      have hle : m ≤ a * j / p ↔ m * p ≤ a * j := Nat.le_div_iff_mul_le hp
      omega
    rw [neg_one_pow_eq, ← Finset.sum_filter, hs]
  rw [Finset.sum_congr rfl step, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have step2 : ∀ m ∈ Ico 1 a, ∑ j ∈ Ico 1 p, (if m * p ≤ a * j then (-1 : ℤ) ^ m else 0) =
      (-1 : ℤ) ^ m * (((p : ℤ) - 1) - ((m * p - 1) / a : ℕ)) := by
    intro m hm
    simp only [mem_Ico] at hm
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_eq p a m hp ha hm.1 hm.2]
    ring
  rw [Finset.sum_congr rfl step2]
  have h1 := neg_one_pow_eq (a - 1)
  rw [Nat.sub_add_cancel ha] at h1
  rw [h1]
  have e3 : ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * (((p : ℤ) - 1) - ((m * p - 1) / a : ℕ)) =
      ((p : ℤ) - 1) * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m -
        ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m * p - 1) / a : ℕ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [e3, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (show 1 ≤ p by omega)]
  push_cast
  ring

/-- Even numerators give zero. -/
lemma F_even (a b : ℕ) (hb : 0 < b) (hcop : Nat.Coprime a b) (he : Even a) :
    ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b) = 0 := by
  have hr : ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b) = ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * (b - j) / b) := by
    rw [Finset.sum_Ico_reflect (fun j => (-1 : ℤ) ^ (a * j / b)) 1 (by omega)]
    congr 1
    ext x; simp only [mem_Ico]; omega
  have hneg : ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * (b - j) / b) = - ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [mem_Ico] at hj
    have hnd : ¬ b ∣ j * a := by
      intro hd
      have : b ∣ j := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_right hd
      exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    have := refl_gen b j a hb hnd (by omega)
    obtain ⟨t, ht⟩ := he
    have e : a * (b - j) / b + 1 + a * j / b = 2 * t := by
      rw [mul_comm a (b - j), mul_comm a j]; omega
    rw [neg_one_pow_eq_pow_mod_two (n := a * (b - j) / b), neg_one_pow_eq_pow_mod_two (n := a * j / b)]
    have hc : (a * (b - j) / b) % 2 = 0 ∧ (a * j / b) % 2 = 1 ∨
        (a * (b - j) / b) % 2 = 1 ∧ (a * j / b) % 2 = 0 := by omega
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  linarith [hr, hneg]

lemma alt_lin (a : ℕ) :
    2 * ((a : ℤ) * (-1) ^ (a + 1) - 2 * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * m) = 1 - (-1) ^ a := by
  induction a with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    rw [Finset.sum_Ico_succ_top (by omega)]
    simp only [pow_succ] at ih ⊢
    push_cast
    linear_combination ih

/-- One Euclid step. -/
lemma F_step (a b : ℕ) (ha : 0 < a) (hb : 1 ≤ b % a) :
    ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b) =
      (if Odd a then ((b / a : ℕ) : ℤ) else 0) + ∑ j ∈ Ico 1 (b % a), (-1 : ℤ) ^ (a * j / (b % a)) := by
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; simp at hb
    · exact h
  rw [inner_eq b a hb0 ha, inner_eq (b % a) a (by omega) ha]
  have hsplit : ∀ m ∈ Ico 1 a, (((m * b - 1) / a : ℕ) : ℤ) = m * ((b / a : ℕ) : ℤ) + ((m * (b % a) - 1) / a : ℕ) := by
    intro m hm
    simp only [mem_Ico] at hm
    have hbd := Nat.div_add_mod b a
    have hmr : 0 < m * (b % a) := Nat.mul_pos (by omega) (by omega)
    have h1 : m * b = a * (m * (b / a)) + m * (b % a) := by
      conv_lhs => rw [← hbd]
      ring
    have h2 : m * b - 1 = (m * (b % a) - 1) + a * (m * (b / a)) := by omega
    rw [h2, Nat.add_mul_div_left _ _ ha]
    push_cast; ring
  rw [Finset.sum_congr rfl (fun m hm => by rw [hsplit m hm])]
  have hsum : ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m : ℤ) * ((b / a : ℕ) : ℤ) + ((m * (b % a) - 1) / a : ℕ)) =
      ((b / a : ℕ) : ℤ) * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * m +
        ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m * (b % a) - 1) / a : ℕ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _; ring
  rw [hsum]
  have hal := alt_lin a
  have hbd : (b : ℤ) = a * ((b / a : ℕ) : ℤ) + ((b % a : ℕ) : ℤ) := by exact_mod_cast (Nat.div_add_mod b a).symm
  have hpow : (-1 : ℤ) ^ (a - 1) = (-1) ^ (a + 1) := by
    rw [show a + 1 = (a - 1) + 2 by omega, pow_add]; simp
  rw [hpow]
  split_ifs with hodd
  · have : (-1 : ℤ) ^ a = -1 := hodd.neg_one_pow
    rw [this] at hal
    have hal' : (a : ℤ) * (-1) ^ (a + 1) - 2 * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * m = 1 := by linarith
    rw [hbd]
    linear_combination ((b / a : ℕ) : ℤ) * hal'
  · have : (-1 : ℤ) ^ a = 1 := (Nat.not_odd_iff_even.mp hodd).neg_one_pow
    rw [this] at hal
    have hal' : (a : ℤ) * (-1) ^ (a + 1) - 2 * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * m = 0 := by linarith
    rw [hbd]
    linear_combination ((b / a : ℕ) : ℤ) * hal'

lemma F_one (p : ℕ) (hp : 0 < p) : ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (1 * j / p) = (p : ℤ) - 1 := by
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (fun j hj => by
    simp only [mem_Ico] at hj
    rw [one_mul, Nat.div_eq_of_lt hj.2, pow_zero])]
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega)]
  simp

lemma coprime_mod (p a : ℕ) (hp : p.Prime) (ha : 2 ≤ a) (hap : a < p) :
    Nat.Coprime a (p % a) ∧ 1 ≤ p % a := by
  have hcop : Nat.Coprime a p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  refine ⟨?_, ?_⟩
  · show Nat.gcd a (p % a) = 1
    rw [Nat.gcd_comm, ← Nat.gcd_rec]
    exact hcop
  · by_contra h
    have h0 : p % a = 0 := by omega
    have hd : a ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd a hd with h1 | h1 <;> omega

lemma adjacent_quotients (a r t : ℕ) (hr : 0 < r) (hra : r ≤ a) :
    ((t + 2) * r - 1) / a ≤ ((t + 1) * r - 1) / a + 1 := by
  have ha : 0 < a := by omega
  have hpos : 0 < (t + 1) * r := by positivity
  have hnum : (t + 2) * r - 1 ≤ ((t + 1) * r - 1) + a := by
    rw [show (t + 2) * r = (t + 1) * r + r by ring]
    omega
  exact (Nat.div_le_div_right hnum).trans_eq (Nat.add_div_right _ ha)

lemma paired_quotients (a r k : ℕ) (hr : 0 < r) (hra : r ≤ a) :
    (∑ t ∈ Ico 1 (2 * k + 1),
      (-1 : ℤ) ^ t * (((t * r - 1) / a : ℕ) : ℤ)) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring,
      sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega),
      show 2 * k + 1 + 1 = 2 * (k + 1) by ring,
      show (-1 : ℤ) ^ (2 * k + 1) = -1 by rw [pow_succ, pow_mul]; norm_num,
      show (-1 : ℤ) ^ (2 * (k + 1)) = 1 by rw [pow_mul]; norm_num]
    have h := adjacent_quotients a r (2 * k) hr hra
    rw [show 2 * k + 2 = 2 * (k + 1) by ring] at h
    simp only [one_mul, neg_one_mul, Nat.cast_succ]
    omega

lemma divisor_partner {p n a : ℕ} (hp : 3 ≤ p) (hlo : 2 * p - 1 ≤ n) (hhi : n ≤ 2 * p + 1)
    (hn : Odd n) (hal : 3 ≤ a) (hau : a < p) (had : a ∣ n) :
    3 ≤ n / a ∧ n / a < p ∧ Odd (n / a) ∧ n / a ∣ n ∧ n / (n / a) = a := by
  have hmul := Nat.mul_div_cancel' had
  have hdl : 3 ≤ n / a := by
    by_contra! hsmall
    have h := Nat.mul_le_mul_left a (show n / a ≤ 2 by omega)
    omega
  have hdu : n / a < p := by
    by_contra! hlarge
    have h := Nat.mul_le_mul hal hlarge
    omega
  have hod : Odd (a * (n / a)) := hmul.symm ▸ hn
  refine ⟨hdl, hdu, (Nat.odd_mul.mp hod).2, ⟨a, by simpa [Nat.mul_comm] using hmul.symm⟩, ?_⟩
  exact Nat.div_eq_of_eq_mul_left (by omega) hmul.symm

lemma partner_sum {p n : ℕ} (hp : 3 ≤ p) (hlo : 2 * p - 1 ≤ n) (hhi : n ≤ 2 * p + 1)
    (hn : Odd n) (f : ℕ → ℤ) :
    ∑ a ∈ ((Ico 3 p).filter Odd).filter (· ∣ n), f (n / a) =
      ∑ a ∈ ((Ico 3 p).filter Odd).filter (· ∣ n), f a := by
  let s := ((Ico 3 p).filter Odd).filter (· ∣ n)
  have pair {a : ℕ} (ha : a ∈ s) : n / a ∈ s ∧ n / (n / a) = a := by
    obtain ⟨ha', hd⟩ := mem_filter.mp ha
    have har := mem_Ico.mp (mem_filter.mp ha').1
    obtain ⟨hbl, hbu, hbo, hbd, hinv⟩ := divisor_partner hp hlo hhi hn har.1 har.2 hd
    exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hbl, hbu⟩, hbo⟩, hbd⟩, hinv⟩
  apply sum_bij (fun a _ => n / a)
  · exact fun _ ha => (pair ha).1
  · intro a ha b hb hab
    simpa only [(pair ha).2, (pair hb).2] using congrArg (n / ·) hab
  · intro b hb
    exact ⟨n / b, (pair hb).1, (pair hb).2⟩
  · intro _ _
    rfl

section

variable (row : ℕ → ℕ → ℤ)

lemma row_step (hrow : ∀ a b, row a b = ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b))
    (a b : ℕ) (ha : 0 < a) (hr : 1 ≤ b % a) (ho : Odd a) :
    row a b = ((b / a : ℕ) : ℤ) + row a (b % a) := by
  simpa only [hrow, if_pos ho] using F_step a b ha hr

lemma odd_rows_sum (hrow : ∀ a b, row a b = ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b))
    (p : ℕ) (hp : p.Prime) :
    Arxiv.«2501.03234».S p = ∑ a ∈ (Ico 1 p).filter Odd, row a p := by
  rw [S_eq p hp]
  simp only [← hrow]
  symm
  apply sum_subset (filter_subset _ _)
  intro a ha he
  have hn : ¬ Odd a := fun ho => he (mem_filter.mpr ⟨ha, ho⟩)
  have har := mem_Ico.mp ha
  have hcop : a.Coprime p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    exact fun hd => (not_le_of_gt har.2) (Nat.le_of_dvd har.1 hd)
  rw [hrow]
  exact F_even a p hp.pos hcop (Nat.not_odd_iff_even.mp hn)

lemma residue_row (hrow : ∀ a b, row a b = ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b))
    (k r : ℕ) (hr : 0 < r) (hra : r < 2 * k + 1) :
    -(k : ℤ) ≤ row (2 * k + 1) r := by
  rw [hrow]
  by_cases hs : r ≤ k + 1
  · have h := sum_le_sum (s := Ico 1 r) (fun j _ =>
      show (-1 : ℤ) ≤ (-1 : ℤ) ^ ((2 * k + 1) * j / r) from
        (neg_one_pow_eq_or ℤ _).elim (fun h => by rw [h]; decide) (fun h => by rw [h]))
    simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_neg_one] at h
    omega
  · rw [inner_eq r (2 * k + 1) hr (by omega), Nat.add_sub_cancel, pow_mul]
    rw [show (-1 : ℤ) ^ 2 = 1 by decide, one_pow, mul_one]
    have h := paired_quotients (2 * k + 1) r k hr hra.le
    omega

lemma residue_row_sharp (hrow : ∀ a b, row a b = ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b))
    (k : ℕ) : row (2 * k + 1) (k + 1) = -(k : ℤ) := by
  rw [hrow]
  have hterm (j : ℕ) (hj : j ∈ Ico 1 (k + 1)) :
      (-1 : ℤ) ^ ((2 * k + 1) * j / (k + 1)) = -1 := by
    obtain ⟨hj1, hjk⟩ := mem_Ico.mp hj
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hi : i + 1 ≤ k := by omega
    have heq : (2 * k + 1) * (i + 1) = (k - i) + (2 * i + 1) * (k + 1) := by
      have hki := Nat.sub_add_cancel (show i ≤ k by omega)
      nlinarith
    rw [heq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega : k - i < k + 1),
      zero_add, pow_succ, pow_mul]
    norm_num
  rw [sum_congr rfl hterm]
  simp

lemma residue_row_positive (hrow : ∀ a b, row a b = ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b))
    (k : ℕ) (hk : 0 < k) :
    row (2 * k + 1) k = (k : ℤ) - 1 := by
  rw [hrow]
  have hterm (j : ℕ) (hj : j ∈ Ico 1 k) :
      (-1 : ℤ) ^ ((2 * k + 1) * j / k) = 1 := by
    rw [show (2 * k + 1) * j = j + 2 * j * k by ring,
      Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (mem_Ico.mp hj).2,
      zero_add, pow_mul]
    norm_num
  rw [sum_congr rfl hterm]
  simp [Nat.cast_sub (by omega : 1 ≤ k)]

lemma divisor_row_minus (hrow : ∀ a b, row a b = ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b))
    (k q : ℕ) (hk : 0 < k) :
    row (2 * k + 1) ((2 * k + 1) * q + k + 1) = (q : ℤ) - k := by
  have hrewrite : (2 * k + 1) * q + k + 1 = (k + 1) + q * (2 * k + 1) := by ring
  have hlt : k + 1 < 2 * k + 1 := by omega
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hmod : ((k + 1) + q * (2 * k + 1)) % (2 * k + 1) = k + 1 := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  have hdiv : ((k + 1) + q * (2 * k + 1)) / (2 * k + 1) = q := by
    rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]
  have hstep := row_step row hrow (2 * k + 1) ((k + 1) + q * (2 * k + 1)) (by omega) (by omega) hodd
  rw [hrewrite]
  rw [hdiv, hmod] at hstep
  change row (2 * k + 1) _ = (q : ℤ) + row (2 * k + 1) (k + 1) at hstep
  rw [hstep, residue_row_sharp row hrow, sub_eq_add_neg]

lemma divisor_row_plus (hrow : ∀ a b, row a b = ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b))
    (k q : ℕ) (hk : 0 < k) :
    row (2 * k + 1) ((2 * k + 1) * q + k) = (q : ℤ) + k - 1 := by
  have hrewrite : (2 * k + 1) * q + k = k + q * (2 * k + 1) := by ring
  have hlt : k < 2 * k + 1 := by omega
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hmod : (k + q * (2 * k + 1)) % (2 * k + 1) = k := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  have hdiv : (k + q * (2 * k + 1)) / (2 * k + 1) = q := by
    rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]
  have hstep := row_step row hrow (2 * k + 1) (k + q * (2 * k + 1)) (by omega) (by omega) hodd
  rw [hrewrite]
  rw [hdiv, hmod] at hstep
  change row (2 * k + 1) _ = (q : ℤ) + row (2 * k + 1) k at hstep
  rw [hstep, residue_row_positive row hrow k hk]
  linarith

lemma row_at_minus_divisor (hrow : ∀ a b, row a b = ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b))
    {p a : ℕ} (hp : 3 ≤ p) (hal : 3 ≤ a) (hau : a < p)
    (ha : Odd a) (hd : a ∣ 2 * p - 1) :
    2 * row a p = (((2 * p - 1) / a : ℕ) : ℤ) - a := by
  have hodd : Odd (2 * p - 1) := ⟨p - 1, by omega⟩
  have hb := divisor_partner hp (le_refl _) (by omega) hodd hal hau hd
  obtain ⟨k, hk⟩ := ha
  obtain ⟨q, hq⟩ := hb.2.2.1
  have hmul := Nat.mul_div_cancel' hd
  have he : p = (2 * k + 1) * q + k + 1 := by
    rw [hq, hk] at hmul
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ 2 * p)]
  rw [hq, hk, he, divisor_row_minus row hrow k q (by omega)]
  push_cast
  ring

lemma row_at_plus_divisor (hrow : ∀ a b, row a b = ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b))
    {p a : ℕ} (hp : 3 ≤ p) (hal : 3 ≤ a) (hau : a < p)
    (ha : Odd a) (hd : a ∣ 2 * p + 1) :
    2 * row a p = (((2 * p + 1) / a : ℕ) : ℤ) + a - 4 := by
  have hodd : Odd (2 * p + 1) := ⟨p, rfl⟩
  have hb := divisor_partner hp (by omega) (le_refl _) hodd hal hau hd
  obtain ⟨k, hk⟩ := ha
  obtain ⟨q, hq⟩ := hb.2.2.1
  have hmul := Nat.mul_div_cancel' hd
  have he : p = (2 * k + 1) * q + k := by
    rw [hq, hk] at hmul
    nlinarith
  rw [hq, hk, he, divisor_row_plus row hrow k q (by omega)]
  push_cast
  ring

lemma divisor_contributions (hrow : ∀ a b, row a b = ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b))
    (p : ℕ) (hp : 3 ≤ p) :
    let s := (Ico 3 p).filter Odd
    (∑ a ∈ s.filter (· ∣ 2 * p - 1), row a p) = 0 ∧
    (∑ a ∈ s.filter (· ∣ 2 * p + 1), row a p) =
      ∑ a ∈ s.filter (· ∣ 2 * p + 1), ((a : ℤ) - 2) := by
  let s := (Ico 3 p).filter Odd
  let minus := s.filter (· ∣ 2 * p - 1)
  let plus := s.filter (· ∣ 2 * p + 1)
  have hm := partner_sum hp (le_refl (2 * p - 1)) (by omega) (show Odd (2 * p - 1) from
    ⟨p - 1, by omega⟩) (fun a => (a : ℤ))
  have hp' := partner_sum hp (by omega) (le_refl (2 * p + 1)) (show Odd (2 * p + 1) from
    ⟨p, rfl⟩) (fun a => (a : ℤ))
  change (∑ a ∈ minus, (((2 * p - 1) / a : ℕ) : ℤ)) = ∑ a ∈ minus, (a : ℤ) at hm
  change (∑ a ∈ plus, (((2 * p + 1) / a : ℕ) : ℤ)) = ∑ a ∈ plus, (a : ℤ) at hp'
  constructor
  · have each (a) (ha : a ∈ minus) := by
      obtain ⟨ha', hd⟩ := mem_filter.mp ha
      obtain ⟨har, ho⟩ := mem_filter.mp ha'
      exact row_at_minus_divisor row hrow hp (mem_Ico.mp har).1 (mem_Ico.mp har).2 ho hd
    have h := sum_congr rfl each
    rw [← mul_sum, sum_sub_distrib, hm, sub_self] at h
    change (∑ a ∈ minus, row a p) = 0
    omega
  · have each (a) (ha : a ∈ plus) := by
      obtain ⟨ha', hd⟩ := mem_filter.mp ha
      obtain ⟨har, ho⟩ := mem_filter.mp ha'
      exact row_at_plus_divisor row hrow hp (mem_Ico.mp har).1 (mem_Ico.mp har).2 ho hd
    have h := sum_congr rfl each
    rw [← mul_sum, sum_sub_distrib, sum_add_distrib, hp'] at h
    change (∑ a ∈ plus, row a p) = ∑ a ∈ plus, ((a : ℤ) - 2)
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at h ⊢
    linarith

lemma remove_divisor_rows (hrow : ∀ a b, row a b = ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b))
    (p : ℕ) (hp : p.Prime) (h : 3 ≤ p) :
    let s := (Ico 3 p).filter Odd
    Arxiv.«2501.03234».S p =
      (p : ℤ) - 1 + (∑ a ∈ s.filter (· ∣ 2 * p + 1), ((a : ℤ) - 2)) +
      ∑ a ∈ s.filter (fun a => ¬ a ∣ 2 * p - 1 ∧ ¬ a ∣ 2 * p + 1), row a p := by
  let s := (Ico 3 p).filter Odd
  have hnot {a : ℕ} (ha : a ∈ s) (hm : a ∣ 2 * p - 1) (hp' : a ∣ 2 * p + 1) : False := by
    have hd := Nat.dvd_sub hp' hm
    rw [show 2 * p + 1 - (2 * p - 1) = 2 by omega] at hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := (mem_Ico.mp (mem_filter.mp ha).1).1
    omega
  have hpartition : (∑ a ∈ s, row a p) =
      (∑ a ∈ s.filter (· ∣ 2 * p - 1), row a p) +
      (∑ a ∈ s.filter (· ∣ 2 * p + 1), row a p) +
      ∑ a ∈ s.filter (fun a => ¬ a ∣ 2 * p - 1 ∧ ¬ a ∣ 2 * p + 1), row a p := by
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro a ha
    by_cases hm : a ∣ 2 * p - 1
    · have hplus : ¬ a ∣ 2 * p + 1 := hnot ha hm
      simp [hm, hplus]
    · by_cases hp' : a ∣ 2 * p + 1 <;> simp [hm, hp']
  have hs : (Ico 1 p).filter Odd = insert 1 s := by
    ext a
    simp only [s, mem_insert, mem_filter, mem_Ico, Nat.odd_iff]
    omega
  have h1 : 1 ∉ s := by simp [s]
  have hvalues := divisor_contributions row hrow p h
  rw [hvalues.1, hvalues.2, zero_add] at hpartition
  dsimp only
  rw [odd_rows_sum row hrow p hp, hs, sum_insert h1, hpartition, add_assoc]
  rw [show row 1 p = (p : ℤ) - 1 by rw [hrow]; exact F_one p hp.pos]

lemma rational_row_bound (hrow : ∀ a b, row a b = ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b))
    (p k : ℕ) (hp : p.Prime) (ha : 2 * k + 1 < p) :
    (p : ℚ) / (2 * (k : ℚ) + 1) - ((k : ℚ) + 1) ≤ (row (2 * k + 1) p : ℚ) := by
  cases k with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_add, div_one, hrow, F_one p hp.pos]
    push_cast
    linarith
  | succ k =>
    let a := 2 * (k + 1) + 1
    have ha' : a < p := ha
    have hpos : 0 < a := by dsimp [a]; omega
    have hr := (coprime_mod p a hp (by dsimp [a]; omega) ha').2
    have hodd : Odd a := ⟨k + 1, rfl⟩
    have hstep : row a p = (p / a : ℕ) + row a (p % a) := by
      exact row_step row hrow a p hpos hr hodd
    have hresidue := residue_row row hrow (k + 1) (p % a) hr (Nat.mod_lt p hpos)
    have hrow' : ((p / a : ℕ) : ℤ) - (k + 1 : ℕ) ≤ row a p := by
      change -((k + 1 : ℕ) : ℤ) ≤ row a (p % a) at hresidue
      omega
    have hrat : ((p / a : ℕ) : ℚ) - (k + 1 : ℕ) ≤ (row a p : ℚ) := by
      exact_mod_cast hrow'
    have hdiv : p < (p / a + 1) * a :=
      (Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_self _)
    have hdiv' : (p : ℚ) / a < ((p / a : ℕ) : ℚ) + 1 := by
      apply (div_lt_iff₀ (by exact_mod_cast hpos : (0 : ℚ) < a)).2
      exact_mod_cast hdiv
    have hcast : (a : ℚ) = 2 * ((k + 1 : ℕ) : ℚ) + 1 := by dsimp [a]; push_cast; ring
    rw [← hcast]
    change _ ≤ (row a p : ℚ)
    linarith

lemma short_rows (hrow : ∀ a b, row a b = ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b))
    (p : ℕ) (hp : p.Prime) (h : 100000 ≤ p) :
    17 * (p : ℤ) < 5 * ∑ k ∈ range 224, row (2 * k + 1) p := by
  have hh : (367 / 100 : ℚ) < ∑ k ∈ range 224, 1 / (2 * (k : ℚ) + 1) := by
    decide +kernel
  have hcost : ∑ k ∈ range 224, ((k : ℚ) + 1) = 25200 := by decide +kernel
  have hsum := sum_le_sum (s := range 224) (fun k hk =>
    rational_row_bound row hrow p k hp (by have := mem_range.mp hk; omega))
  simp only [div_eq_mul_inv, sum_sub_distrib, ← mul_sum, one_mul] at hsum hh
  rw [hcost] at hsum
  have hpq : (100000 : ℚ) ≤ p := by exact_mod_cast h
  have hmul := mul_lt_mul_of_pos_left hh (by positivity : (0 : ℚ) < p)
  have high : 17 * (p : ℚ) < 5 * ∑ k ∈ range 224, (row (2 * k + 1) p : ℚ) := by
    linarith
  exact_mod_cast high

lemma sum_eq_head_add_tail (hrow : ∀ a b, row a b = ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b))
    (p : ℕ) (hp : p.Prime) (h : 100000 ≤ p) :
    Arxiv.«2501.03234».S p = (∑ k ∈ range 224, row (2 * k + 1) p) +
      ∑ k ∈ Ico 224 (p / 2), row (2 * k + 1) p := by
  have hpodd := hp.odd_of_ne_two (by omega)
  have hrep : 2 * (p / 2) + 1 = p := by
    have := Nat.odd_iff.mp hpodd
    omega
  have hodds := OMA.R_Arxiv_2501_03234_conjecture_4_2_R1.odd_filter_eq (p / 2)
  rw [hrep] at hodds
  rw [odd_rows_sum row hrow p hp, hodds, sum_image (fun x _ y _ hxy => by omega),
    sum_range_add_sum_Ico _ (by omega : 224 ≤ p / 2)]

end

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_4_2_R1.H2 := by
  intro hprime hcomposite p hp hlarge _
  let row (a b : ℕ) := ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b)
  have hrow (a b : ℕ) : row a b = ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b) := rfl
  by_cases ht : 5 * (∑ k ∈ Ico 224 (p / 2), row (2 * k + 1) p) < -(7 * (p : ℤ))
  · let s := (Ico 3 p).filter Odd
    have heq := remove_divisor_rows row hrow p hp (by omega)
    change Arxiv.«2501.03234».S p = (p : ℤ) - 1 +
      (∑ a ∈ s.filter (· ∣ 2 * p + 1), ((a : ℤ) - 2)) +
      ∑ a ∈ s.filter (fun a => ¬ a ∣ 2 * p - 1 ∧ ¬ a ∣ 2 * p + 1), row a p at heq
    by_cases hq : (2 * p + 1).Prime
    · have hnone {a : ℕ} (ha : a ∈ s) : ¬ a ∣ 2 * p + 1 := by
        intro hd
        have har := mem_Ico.mp (mem_filter.mp ha).1
        rcases hq.eq_one_or_self_of_dvd a hd with he | he <;> omega
      have hempty : s.filter (· ∣ 2 * p + 1) = ∅ := by
        ext a
        simp only [mem_filter, notMem_empty, iff_false]
        rintro ⟨ha, hd⟩
        exact hnone ha hd
      have hset : s.filter (fun a => ¬ a ∣ 2 * p - 1 ∧ ¬ a ∣ 2 * p + 1) =
          s.filter (fun a => ¬ a ∣ 2 * p - 1) := by
        ext a
        simp only [mem_filter]
        exact ⟨fun ha => ⟨ha.1, ha.2.1⟩, fun ha => ⟨ha.1, ha.2, hnone ha.1⟩⟩
      rw [hempty, sum_empty, add_zero, hset] at heq
      have hr : (p : ℤ) + 1 < ∑ a ∈ s.filter (fun a => ¬ a ∣ 2 * p - 1), row a p :=
        hprime p hp hlarge hq ht
      omega
    · have hr : (p : ℤ) + 1 < (∑ a ∈ s.filter (· ∣ 2 * p + 1), ((a : ℤ) - 2)) +
          ∑ a ∈ s.filter (fun a => ¬ a ∣ 2 * p - 1 ∧ ¬ a ∣ 2 * p + 1), row a p :=
        hcomposite p hp hlarge hq ht
      omega
  · rw [sum_eq_head_add_tail row hrow p hp hlarge]
    linarith [short_rows row hrow p hp hlarge, le_of_not_gt ht]

end OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R3

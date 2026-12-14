import OMAStatements.S_mo_395035

/-!
# Small-radical sums for odd integers and twice odd integers

Brüdern and Robert's coprime-power construction gives two positive summands with
`rad(m)^2 ≤ 21 * m`. A common factor `d` with `21 * rad(d)^2 ≤ d` upgrades such a
representation to the exact endpoint. In particular, this covers large multiples of 128.
Positive sums of two squares also have the required representation. Multiplication by
a square preserves representability, so removing all powers of four leaves two cases,
according as the remaining integer is odd or twice odd.

Source of the coprime-power construction:
Jörg Brüdern and Olivier Robert, On the sum of two powered numbers,
https://doi.org/10.4064/aa230609-26-9.
-/

namespace OMA.R_mo_395035_R1

open OMA.S_mo_395035

private abbrev Representable (n : ℕ) : Prop :=
  ∃ a ∈ A2, ∃ b ∈ A2, a + b = n

private abbrev Covered (n : ℕ) : Prop :=
  (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 = n) ∨
  (∃ d k : ℕ, 2 ≤ k ∧ 21 * rad d ^ 2 ≤ d ∧ n = d * k)

private theorem rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private theorem rad_mul_le (a b : ℕ) : rad (a * b) ≤ rad a * rad b := by
  calc
    rad (a * b) = 1 * rad (a * b) := (one_mul _).symm
    _ ≤ rad (a.gcd b) * rad (a * b) := Nat.mul_le_mul_right _ (rad_pos _)
    _ = rad a * rad b := Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul a b id

private theorem rad_prime_pow_le {p : ℕ} (hp : p.Prime) (k : ℕ) : rad (p ^ k) ≤ p := by
  cases k with
  | zero => simpa [rad] using hp.one_lt.le
  | succ k => simp [rad, Nat.primeFactors_pow_succ, hp]

private theorem rad_le {n : ℕ} (hn : 0 < n) : rad n ≤ n :=
  Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

private theorem sq_mem {x : ℕ} (hx : 0 < x) : x ^ 2 ∈ A2 := by
  have hr : rad (x ^ 2) = rad x := by simp [rad, Nat.primeFactors_pow]
  exact ⟨pow_pos hx _, hr ▸ Nat.pow_le_pow_left (rad_le hx) 2⟩

private theorem scaled_mem {c d a : ℕ} (hd : 0 < d) (ha : 0 < a)
    (hd' : c * rad d ^ 2 ≤ d) (ha' : rad a ^ 2 ≤ c * a) : d * a ∈ A2 := by
  refine ⟨Nat.mul_pos hd ha, ?_⟩
  calc
    rad (d * a) ^ 2 ≤ (rad d * rad a) ^ 2 := Nat.pow_le_pow_left (rad_mul_le d a) 2
    _ = rad d ^ 2 * rad a ^ 2 := by ring
    _ ≤ rad d ^ 2 * (c * a) := Nat.mul_le_mul_left _ ha'
    _ = (c * rad d ^ 2) * a := by ring
    _ ≤ d * a := Nat.mul_le_mul_right _ hd'

private theorem pow_two_bracket {n : ℕ} (hn : 2 ≤ n) :
    ∃ j : ℕ, 21 * (2 ^ j) ^ 2 < 16 * n ∧ 4 * n ≤ 21 * (2 ^ j) ^ 2 := by
  let P (j : ℕ) := 16 * n ≤ 21 * (2 ^ j) ^ 2
  have hex : ∃ j, P j := by
    let j := (Nat.log 2 (16 * n)).succ
    have hj : 16 * n < (2 : ℕ) ^ j := Nat.lt_pow_succ_log_self (by decide) _
    refine ⟨j, ?_⟩
    dsimp only [P]
    nlinarith [Nat.le_mul_self ((2 : ℕ) ^ j)]
  have hne : Nat.find hex ≠ 0 := by
    intro hz
    have hs := Nat.find_spec hex
    simp [P, hz] at hs
    omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hlo := Nat.find_min hex (show j < Nat.find hex by omega)
  have hhi := Nat.find_spec hex
  dsimp [P] at hlo hhi
  rw [hj, pow_succ (2 : ℕ) j] at hhi
  exact ⟨j, Nat.lt_of_not_ge hlo, by nlinarith⟩

private theorem pow_three_bracket {A n : ℕ} (hA : 0 < A) (hAn : A < n) :
    ∃ j : ℕ, A * 3 ^ j < n ∧ n ≤ 3 * (A * 3 ^ j) := by
  let P (j : ℕ) := n ≤ A * 3 ^ j
  have hex : ∃ j, P j := by
    let j := (Nat.log 3 n).succ
    have hj : n < (3 : ℕ) ^ j := Nat.lt_pow_succ_log_self (by decide) _
    exact ⟨j, hj.le.trans (by simpa using Nat.mul_le_mul_right ((3 : ℕ) ^ j) hA)⟩
  have hne : Nat.find hex ≠ 0 := by
    intro hz
    have hs := Nat.find_spec hex
    simp [P, hz, Nat.not_le_of_gt hAn] at hs
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hlo := Nat.find_min hex (show j < Nat.find hex by omega)
  have hhi := Nat.find_spec hex
  dsimp [P] at hlo hhi
  rw [hj, pow_succ (3 : ℕ) j] at hhi
  exact ⟨j, Nat.lt_of_not_ge hlo, by nlinarith⟩

private theorem bounded_summands {n : ℕ} (hn : 2 ≤ n) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ rad a ^ 2 ≤ 21 * a ∧ rad b ^ 2 ≤ 21 * b ∧ a + b = n := by
  obtain ⟨i, hi, hi'⟩ := pow_two_bracket hn
  let A : ℕ := 2 ^ i
  change 21 * A ^ 2 < 16 * n at hi
  change 4 * n ≤ 21 * A ^ 2 at hi'
  have hA : 0 < A := by dsimp [A]; positivity
  have hAn : A < n := by nlinarith [Nat.le_mul_self A]
  obtain ⟨j, hj, hj'⟩ := pow_three_bracket hA hAn
  let B : ℕ := 3 ^ j
  change A * B < n at hj
  change n ≤ 3 * (A * B) at hj'
  have hB : 0 < B := by dsimp [B]; positivity
  have hcop : A.Coprime B := (show Nat.Coprime 2 3 by decide).pow i j
  let s := Nat.chineseRemainder hcop n 0
  have hex : ∃ v : ℕ, 0 < v ∧ v ≤ A * B ∧ v ≡ n [MOD A] ∧ B ∣ v := by
    by_cases hz : s.val = 0
    · refine ⟨A * B, Nat.mul_pos hA hB, le_rfl, ?_, dvd_mul_left B A⟩
      have hzero : 0 ≡ n [MOD A] := hz ▸ s.property.1
      exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right A B)).trans hzero
    · exact ⟨s, Nat.pos_of_ne_zero hz,
        (Nat.chineseRemainder_lt_mul hcop n 0 hA.ne' hB.ne').le,
        s.property.1, Nat.modEq_zero_iff_dvd.mp s.property.2⟩
  obtain ⟨v, hv, hvle, hvmod, hBdvd⟩ := hex
  have hvn : v < n := hvle.trans_lt hj
  obtain ⟨x, hx⟩ := hvmod.dvd'
  obtain ⟨y, hy⟩ := hBdvd
  have hleft : 0 < A * x := by omega
  have hright : 0 < B * y := hy ▸ hv
  have hxpos := Nat.pos_of_mul_pos_left hleft
  have hypos := Nat.pos_of_mul_pos_left hright
  have hxle : A * x ≤ n := by omega
  have hyle : y ≤ A := Nat.le_of_mul_le_mul_left (by simpa [hy, mul_comm A B] using hvle) hB
  have hscaleA : 4 * x ≤ 21 * A := by
    apply Nat.le_of_mul_le_mul_right _ hA
    nlinarith
  have hratio : 21 * A < 48 * B := by
    have hmul : (21 * A) * A < (48 * B) * A := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hscaleB : 9 * y ≤ 21 * B := by omega
  have hrA : rad (A * x) ≤ 2 * x :=
    (rad_mul_le A x).trans (Nat.mul_le_mul (rad_prime_pow_le Nat.prime_two i) (rad_le hxpos))
  have hrB : rad (B * y) ≤ 3 * y :=
    (rad_mul_le B y).trans
      (Nat.mul_le_mul (rad_prime_pow_le Nat.prime_three j) (rad_le hypos))
  refine ⟨A * x, B * y, hleft, hright, ?_, ?_, by omega⟩
  · calc
      rad (A * x) ^ 2 ≤ (2 * x) ^ 2 := Nat.pow_le_pow_left hrA 2
      _ = (4 * x) * x := by ring
      _ ≤ (21 * A) * x := Nat.mul_le_mul_right _ hscaleA
      _ = 21 * (A * x) := mul_assoc ..
  · calc
      rad (B * y) ^ 2 ≤ (3 * y) ^ 2 := Nat.pow_le_pow_left hrB 2
      _ = (9 * y) * y := by ring
      _ ≤ (21 * B) * y := Nat.mul_le_mul_right _ hscaleB
      _ = 21 * (B * y) := mul_assoc ..

private theorem of_covered {n : ℕ} (h : Covered n) : Representable n := by
  rcases h with ⟨x, y, hx, hy, hxy⟩ | ⟨d, k, hk, hd, rfl⟩
  · exact ⟨x ^ 2, sq_mem hx, y ^ 2, sq_mem hy, hxy⟩
  · obtain ⟨a, b, ha, hb, ha', hb', rfl⟩ := bounded_summands hk
    have hdpos := lt_of_lt_of_le (Nat.mul_pos (by decide) (pow_pos (rad_pos d) 2)) hd
    exact ⟨d * a, scaled_mem hdpos ha hd ha', d * b, scaled_mem hdpos hb hd hb', (mul_add ..).symm⟩

private theorem mul_sq {n x : ℕ} (h : Representable n) (hx : 0 < x) :
    Representable (x ^ 2 * n) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  obtain ⟨hxpos, hrad⟩ := sq_mem hx
  exact ⟨x ^ 2 * a, scaled_mem (c := 1) hxpos ha.1 (by simpa using hrad) (by simpa using ha.2),
    x ^ 2 * b, scaled_mem (c := 1) hxpos hb.1 (by simpa using hrad) (by simpa using hb.2),
    (mul_add ..).symm⟩

/-- The remaining odd integers. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n % 2 = 1 →
    ¬ ((∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 = n) ∨
       (∃ d k : ℕ, 2 ≤ k ∧ 21 * rad d ^ 2 ≤ d ∧ n = d * k)) →
    ∃ a ∈ A2, ∃ b ∈ A2, a + b = n

/-- The remaining integers that are twice odd. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n % 4 = 2 →
    ¬ ((∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 = n) ∨
       (∃ d k : ℕ, 2 ≤ k ∧ 21 * rad d ^ 2 ≤ d ∧ n = d * k)) →
    ∃ a ∈ A2, ∃ b ∈ A2, a + b = n

theorem main : H1 → H2 → type_of% @OMA.S_mo_395035.main := by
  rintro ⟨N1, h1⟩ ⟨N2, h2⟩
  change {n : ℕ | ¬ Representable n}.Finite
  refine (Set.finite_Iio (128 * (N1 + N2 + 2))).subset ?_
  intro n hn
  change ¬ Representable n at hn
  change n < 128 * (N1 + N2 + 2)
  by_contra! hlarge
  apply hn
  by_cases h128 : 128 ∣ n
  · obtain ⟨k, hk⟩ := h128
    have hrad : rad 128 = 2 := by
      have hf := Nat.primeFactors_prime_pow (by decide : 7 ≠ 0) Nat.prime_two
      change (128 : ℕ).primeFactors = {2} at hf
      simp [rad, hf]
    exact of_covered (Or.inr ⟨128, k, by omega, by rw [hrad]; decide, hk⟩)
  obtain ⟨e, m, hm4, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show n ≠ 0 by omega) 4 (by decide)
  have he : e ≤ 3 := by
    by_contra! helarge
    apply h128
    rw [hm]
    exact (by decide : 128 ∣ (4 : ℕ) ^ 4).trans
      (dvd_mul_of_dvd_left (pow_dvd_pow 4 (by omega)) m)
  have hpow : (4 : ℕ) ^ e ≤ 64 := Nat.pow_le_pow_right (by decide) he
  have hnm : n ≤ 64 * m := hm ▸ Nat.mul_le_mul_right m hpow
  have hmod : m % 4 ≠ 0 := fun h => hm4 (Nat.dvd_of_mod_eq_zero h)
  have hrep : Representable m := by
    by_cases hc : Covered m
    · exact of_covered hc
    by_cases hodd : m % 2 = 1
    · exact h1 m (by omega) hodd hc
    · exact h2 m (by omega) (by omega) hc
  rw [hm, show (4 : ℕ) = 2 ^ 2 by decide, pow_right_comm]
  exact mul_sq hrep (by positivity)

end OMA.R_mo_395035_R1

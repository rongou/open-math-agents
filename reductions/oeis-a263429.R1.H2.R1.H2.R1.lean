import OMAReductions.R_oeis_a263429_R1_H2_R1

-- Reduction of oeis-a263429.R1.H2.R1.H2
-- Credit: @Eloitor

/-!
Write S for the full inverse-square sum and A for the half inverse-cube sum.
Comparing two sets of representatives up to sign gives 3S = -pA modulo p³.
A product calculation rules out both 16843 and 2124679 even though the
ordinary test modulo p² for S is inconclusive there.

Let x = B_{p-3} and y = B_{2p-4}. We prove that S vanishes if and only if
p divides both numerators and 8x = 3y modulo p² after clearing denominators.
H1 excludes simultaneous divisibility by p². H2 excludes a prescribed
nonzero ratio of the residues after division by p.
-/

namespace OMA.R_oeis_a263429_R1_H2_R1_H2_R1

open Finset

/-- For the remaining primes, the two Bernoulli numerators cannot both vanish
modulo p². -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p → p % 4 = 3 → p ≠ 16843 → p ≠ 2124679 →
  (p : ℤ) ^ 2 ∣ (bernoulli (p - 3)).num → ¬ (p : ℤ) ^ 2 ∣ (bernoulli (2 * p - 4)).num

/-- If both first digits vanish but the first numerator has valuation one,
the next digits, with denominators cleared, avoid the ratio 3 to 8. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p → p % 4 = 3 → p ≠ 16843 → p ≠ 2124679 →
  let x := bernoulli (p - 3)
  let y := bernoulli (2 * p - 4)
  (p : ℤ) ∣ x.num → (p : ℤ) ∣ y.num → ¬ (p : ℤ) ^ 2 ∣ x.num →
  (8 : ZMod p) * ↑(x.num / p) * y.den ≠ (3 : ZMod p) * ↑(y.num / p) * x.den

-- Both k and 2*k, for 1 ≤ k ≤ p/2, give representatives up to sign.
lemma paired {M : Type*} [AddCommMonoid M] {p a : ℕ} (hodd : p % 2 = 1)
    (ha : a = 1 ∨ a = 2) (f : ℕ → M) :
    ∑ j ∈ Ico 1 p, f j =
      ∑ k ∈ Icc 1 (p / 2), (f (a * k) + f (p - a * k)) := by
  let s := Icc 1 (p / 2)
  have he : Ico 1 p = s.image (fun k => a * k) ∪ s.image (fun k => p - a * k) := by
    ext j
    simp only [s, mem_Ico, mem_union, mem_image, mem_Icc]
    constructor
    · intro hj
      rcases ha with rfl | rfl
      · by_cases h : j ≤ p / 2
        · exact Or.inl ⟨j, by omega⟩
        · exact Or.inr ⟨p - j, by omega⟩
      · by_cases h : j % 2 = 0
        · exact Or.inl ⟨j / 2, by omega⟩
        · exact Or.inr ⟨(p - j) / 2, by omega⟩
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> rcases ha with rfl | rfl <;> omega
  have hd : Disjoint (s.image (fun k => a * k)) (s.image (fun k => p - a * k)) := by
    simp only [disjoint_left, s, mem_image, mem_Icc]
    rintro j ⟨k, hk, rfl⟩ ⟨l, hl, h⟩
    rcases ha with rfl | rfl <;> omega
  rw [he, sum_union hd, sum_image, sum_image, sum_add_distrib]
  all_goals
    intro k hk l hl h
    change k ∈ Icc 1 (p / 2) at hk
    change l ∈ Icc 1 (p / 2) at hl
    simp only [mem_Icc] at hk hl
    dsimp at h
    rcases ha with rfl | rfl <;> omega

lemma small_unit {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hkp : k < p) (e : ℕ) :
    IsUnit (k : ZMod (p ^ e)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk hkp)).symm).pow_right e

lemma reflected {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hkp : k < p) :
    ((↑(p - k) : ZMod (p ^ 3))⁻¹) =
      -((k : ZMod (p ^ 3))⁻¹) - p * ((k : ZMod (p ^ 3))⁻¹) ^ 2 -
        (p : ZMod (p ^ 3)) ^ 2 * ((k : ZMod (p ^ 3))⁻¹) ^ 3 := by
  have hu := small_unit hp (Nat.sub_pos_of_lt hkp) (show p - k < p by omega) 3
  apply hu.mul_left_cancel
  rw [ZMod.mul_inv_of_unit _ hu, Nat.cast_sub hkp.le]
  have hz : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hx := ZMod.mul_inv_of_unit _ (small_unit hp hk hkp 3)
  generalize (k : ZMod (p ^ 3))⁻¹ = x at *
  linear_combination -(1 + p * x + (p : ZMod (p ^ 3)) ^ 2 * x ^ 2) * hx + x ^ 3 * hz

/-- Scale the two sums by a⁴ to keep all coefficients integral.
Use the second equality at a = 1 and a = 2 to eliminate the fourth moment. -/
lemma moments {p a : ℕ} (hp : p.Prime) (h : 7 ≤ p) (ha : a = 1 ∨ a = 2) :
    let S := fun e : ℕ => ∑ j ∈ Ico 1 p, ((j : ZMod (p ^ 3))⁻¹) ^ e
    let A := fun e : ℕ => ∑ k ∈ Icc 1 (p / 2), ((k : ZMod (p ^ 3))⁻¹) ^ e
    (a : ZMod (p ^ 3)) ^ 4 * S 2 =
        2 * a ^ 2 * A 2 + 2 * a * p * A 3 + 3 * (p : ZMod (p ^ 3)) ^ 2 * A 4 ∧
    (a : ZMod (p ^ 3)) ^ 4 * (p : ZMod (p ^ 3)) ^ 2 * S 4 = 2 * (p : ZMod (p ^ 3)) ^ 2 * A 4 := by
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hz : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have term (k : ℕ) (hk : k ∈ Icc 1 (p / 2)) :
      let x := ((k : ZMod (p ^ 3))⁻¹)
      let y := ((↑(a * k) : ZMod (p ^ 3))⁻¹)
      let z := ((↑(p - a * k) : ZMod (p ^ 3))⁻¹)
      (a : ZMod (p ^ 3)) ^ 4 * (y ^ 2 + z ^ 2) =
          2 * a ^ 2 * x ^ 2 + 2 * a * p * x ^ 3 + 3 * (p : ZMod (p ^ 3)) ^ 2 * x ^ 4 ∧
      (a : ZMod (p ^ 3)) ^ 4 * (p : ZMod (p ^ 3)) ^ 2 * (y ^ 4 + z ^ 4) =
          2 * (p : ZMod (p ^ 3)) ^ 2 * x ^ 4 := by
    rw [mem_Icc] at hk
    have hak : 0 < a * k ∧ a * k < p := by rcases ha with rfl | rfl <;> omega
    have he : (k : ZMod (p ^ 3))⁻¹ = a * (↑(a * k) : ZMod (p ^ 3))⁻¹ := by
      have hu := small_unit hp hk.1 (show k < p by omega) 3
      apply hu.mul_left_cancel
      rw [ZMod.mul_inv_of_unit _ hu, ← mul_assoc, mul_comm (k : ZMod (p ^ 3)), ← Nat.cast_mul,
        ZMod.mul_inv_of_unit _ (small_unit hp hak.1 hak.2 3)]
    dsimp only
    rw [reflected hp hak.1 hak.2, he]
    generalize (↑(a * k) : ZMod (p ^ 3))⁻¹ = y
    constructor <;> ring_nf <;> simp (disch := decide) only [show ∀ n : ℕ, 3 ≤ n → (p : ZMod (p ^ 3)) ^ n = 0 from
      fun n hn => pow_eq_zero_of_le hn hz] <;> ring
  dsimp only
  constructor
  · rw [paired ho ha, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k hk => (term k hk).1
  · rw [paired ho ha, mul_sum, mul_sum]
    exact sum_congr rfl fun k hk => (term k hk).2

/-- The inverse-square sum modulo p³ is determined by the half inverse-cube sum. -/
lemma cube_identity {p : ℕ} (hp : p.Prime) (h : 7 ≤ p) :
    3 * (∑ j ∈ Ico 1 p, ((j : ZMod (p ^ 3))⁻¹) ^ 2) =
      -(p : ZMod (p ^ 3)) * ∑ k ∈ Icc 1 (p / 2), ((k : ZMod (p ^ 3))⁻¹) ^ 3 := by
  obtain ⟨h₁, g₁⟩ := moments (a := 1) hp h (.inl rfl)
  obtain ⟨h₂, g₂⟩ := moments (a := 2) hp h (.inr rfl)
  push_cast at h₁ h₂ g₁ g₂
  have u2 : IsUnit (2 : ZMod (p ^ 3)) := small_unit hp (by decide : 0 < 2) (by omega) 3
  have u5 : IsUnit (5 : ZMod (p ^ 3)) := small_unit hp (by decide : 0 < 5) (by omega) 3
  apply ((u2.pow 3).mul u5).mul_left_cancel
  linear_combination 10 * h₂ - 40 * h₁ + 48 * g₁ - 3 * g₂

lemma cube_test {p : ℕ} (hp : p.Prime) (h : 7 ≤ p) :
    (∑ j ∈ Ico 1 p, ((j : ZMod (p ^ 3))⁻¹) ^ 2) = 0 ↔
      (∑ k ∈ Icc 1 (p / 2), ((k : ZMod (p ^ 2))⁻¹) ^ 3) = 0 := by
  let f := ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2))
  have red (x : ZMod (p ^ 3)) : -(p : ZMod (p ^ 3)) * x = 0 ↔ f x = 0 := by
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [neg_mul, neg_eq_zero, ← ZMod.natCast_zmod_val x, map_natCast, ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
    generalize x.val = n
    rw [show p ^ 3 = p * p ^ 2 by ring]
    exact ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos, Nat.mul_dvd_mul_left p⟩
  have u3 : IsUnit (3 : ZMod (p ^ 3)) := small_unit hp (by decide : 0 < 3) (by omega) 3
  rw [← u3.mul_right_inj, mul_zero, cube_identity hp h, red, map_sum]
  refine Eq.congr_left (sum_congr rfl fun k hk => ?_)
  rw [mem_Icc] at hk
  have hk' : k < p := by omega
  rw [map_pow]
  congr 1
  apply (small_unit hp hk.1 hk' 2).mul_left_cancel
  rw [ZMod.mul_inv_of_unit _ (small_unit hp hk.1 hk' 2), ← map_natCast f k, ← map_mul,
      ZMod.mul_inv_of_unit _ (small_unit hp hk.1 hk' 3), map_one]
lemma fourth_vanish {p : ℕ} (hp : p.Prime) (h : 7 ≤ p) :
    (p : ZMod (p ^ 3)) ^ 2 * (∑ k ∈ Icc 1 (p / 2), ((k : ZMod (p ^ 3))⁻¹) ^ 4) = 0 := by
  have g₁ := (moments (a := 1) hp h (.inl rfl)).2
  have g₂ := (moments (a := 2) hp h (.inr rfl)).2
  push_cast at g₁ g₂
  have u2 : IsUnit (2 : ZMod (p ^ 3)) := small_unit hp (by decide : 0 < 2) (by omega) 3
  have u3 : IsUnit (3 : ZMod (p ^ 3)) := small_unit hp (by decide : 0 < 3) (by omega) 3
  have u5 : IsUnit (5 : ZMod (p ^ 3)) := small_unit hp (by decide : 0 < 5) (by omega) 3
  apply (u2.mul (u3.mul u5)).mul_left_cancel
  linear_combination g₂ - 16 * g₁

lemma fermat_lift {p k n : ℕ} (hp : p.Prime) (hk : 0 < k) (hlt : k < p) (hd : p - 1 ∣ n) :
    ∃ c : ZMod (p ^ 3), (k : ZMod (p ^ 3)) ^ n = 1 + (p : ZMod (p ^ 3)) * c := by
  have hc := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk hlt)).symm
  have hh : k ^ n ≡ 1 [MOD p] := by
    obtain ⟨d, rfl⟩ := hd
    rw [pow_mul]
    simpa using (Nat.ModEq.pow_card_sub_one_eq_one hp hc).pow d
  have hdiv : p ∣ k ^ n - 1 := Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hk) |>.mp hh.symm
  obtain ⟨c, hc'⟩ := hdiv
  refine ⟨c, ?_⟩
  have hkn := Nat.one_le_pow n k hk
  rw [← Nat.cast_pow, show k ^ n = 1 + p * c by omega]
  push_cast
  rfl

lemma half_power {p n : ℕ} (hp : p.Prime) (h : 7 ≤ p) (hn : 4 ≤ n) (hd : p - 1 ∣ n + 2) :
    (p : ZMod (p ^ 3)) ^ 2 * (∑ k ∈ Icc 1 (p / 2), (k : ZMod (p ^ 3)) ^ (n - 2)) = 0 := by
  rw [← fourth_vanish hp h, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_Icc] at hk
  have hlt : k < p := by omega
  obtain ⟨c, hc⟩ := fermat_lift hp hk.1 hlt hd
  have hu := small_unit hp hk.1 hlt 3
  apply (hu.pow 4).mul_left_cancel
  rw [mul_left_comm, mul_left_comm ((k : ZMod (p ^ 3)) ^ 4) ((p : ZMod (p ^ 3)) ^ 2),
    ← pow_add, show 4 + (n - 2) = n + 2 by omega, hc, ← mul_pow, ZMod.mul_inv_of_unit _ hu, one_pow]
  have hz : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  linear_combination c * hz

lemma taylor {R : Type*} [CommRing R] (x t : R) (ht : t ^ 3 = 0) (m : ℕ) :
    2 * (x - t) ^ (m + 2) = 2 * x ^ (m + 2) - 2 * (m + 2 : R) * t * x ^ (m + 1) +
      (m + 2 : R) * (m + 1) * t ^ 2 * x ^ m := by
  induction m with
  | zero => norm_num; ring
  | succ m ih =>
    push_cast
    linear_combination (x - t) * ih - (m + 2 : R) * (m + 1) * x ^ m * ht

lemma even_expansion {p n a : ℕ} (hp : p.Prime) (h : 7 ≤ p) (hn : 4 ≤ n)
    (he : Even n) (hd : p - 1 ∣ n + 2) (ha : a = 1 ∨ a = 2) :
    let S := ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 3)) ^ n
    let T := fun e : ℕ => ∑ k ∈ Icc 1 (p / 2), (k : ZMod (p ^ 3)) ^ e
    2 * S = 4 * (a : ZMod (p ^ 3)) ^ n * T n - 2 * n * a ^ (n - 1) * (p * T (n - 1)) := by
  intro S T
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hz : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hv : (p : ZMod (p ^ 3)) ^ 2 * T (n - 2) = 0 := half_power hp h hn hd
  let c : ZMod (p ^ 3) := n * (n - 1 : ZMod (p ^ 3)) * a ^ (n - 2)
  rw [← add_zero (_ - _), ← mul_zero c, ← hv]
  unfold S T
  rw [paired ho ha]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hle : a * k ≤ p := by rw [mem_Icc] at hk; rcases ha with rfl | rfl <;> omega
  rw [Nat.cast_sub hle, Nat.cast_mul, ← neg_sub ((a : ZMod (p ^ 3)) * k), he.neg_pow]
  have ht := taylor ((a : ZMod (p ^ 3)) * k) p hz (n - 2)
  rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega, Nat.cast_sub (show 2 ≤ n by omega)] at ht
  simp only [mul_pow, Nat.cast_ofNat] at ht ⊢
  unfold c
  linear_combination ht

/-- Apply the same two pairings to positive even powers. The lower-order sum
in the Taylor expansion vanishes by half_power, and the half n-th powers cancel. -/
lemma power_relation {p n : ℕ} (hp : p.Prime) (h : 7 ≤ p) (hn : 4 ≤ n)
    (he : Even n) (hd : p - 1 ∣ n + 2) :
    let S := ∑ k ∈ Ico 1 p, (k : ZMod (p ^ 3)) ^ n
    let T := (p : ZMod (p ^ 3)) * ∑ k ∈ Icc 1 (p / 2), (k : ZMod (p ^ 3)) ^ (n - 1)
    let w := (2 : ZMod (p ^ 3)) ^ (n + 2)
    2 * (4 - w) * S = n * w * T := by
  have h₁ := even_expansion hp h hn he hd (a := 1) (.inl rfl)
  have h₂ := even_expansion hp h hn he hd (a := 2) (.inr rfl)
  simp only [Nat.cast_one, one_pow, Nat.cast_ofNat, mul_one] at h₁ h₂
  dsimp only
  have e : (2 : ZMod (p ^ 3)) ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ']
  rw [pow_add, e]
  rw [e] at h₂
  linear_combination 4 * h₂ - 8 * (2 : ZMod (p ^ 3)) ^ (n - 1) * h₁

/-- Fermat gives u = k^(p-1) ≡ 1 modulo p. Multiplying (u-1)² by p/k³
relates the two power sums to the half inverse-cube sum modulo p³. -/
lemma lift_pair {p : ℕ} (hp : p.Prime) (h : 7 ≤ p) :
    let T := fun n : ℕ => (p : ZMod (p ^ 3)) * ∑ k ∈ Icc 1 (p / 2), (k : ZMod (p ^ 3)) ^ (n - 1)
    (∑ j ∈ Ico 1 p, ((j : ZMod (p ^ 3))⁻¹) ^ 2) = 0 ↔
      T (2 * p - 4) = 2 * T (p - 3) ∧ (p : ZMod (p ^ 3)) * T (p - 3) = 0 := by
  intro T
  have hp3 : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have term (k : ℕ) (hk : k ∈ Icc 1 (p / 2)) :
      let x : ZMod (p ^ 3) := k
      (p : ZMod (p ^ 3)) * x ^ (2 * p - 4 - 1) + p * (x⁻¹) ^ 3 = 2 * (p * x ^ (p - 3 - 1)) ∧
        (p : ZMod (p ^ 3)) * (p * x ^ (p - 3 - 1)) = p * (p * (x⁻¹) ^ 3) := by
    intro x
    rw [mem_Icc] at hk
    have hlt : k < p := by omega
    obtain ⟨c, hc⟩ := fermat_lift hp hk.1 hlt (dvd_refl (p - 1))
    have hu : IsUnit x := small_unit hp hk.1 hlt 3
    have h₁ : x ^ (p - 3 - 1) = (1 + (p : ZMod (p ^ 3)) * c) * (x⁻¹) ^ 3 := by
      rw [← hc]
      change _ = x ^ (p - 1) * (x⁻¹) ^ 3
      conv_rhs => rw [show p - 1 = p - 3 - 1 + 3 by omega, pow_add, mul_assoc, ← mul_pow,
        ZMod.mul_inv_of_unit _ hu, one_pow, mul_one]
    rw [show 2 * p - 4 - 1 = (p - 1) + (p - 3 - 1) by omega, pow_add, h₁, show x ^ (p - 1) = _ from hc]
    constructor
    · linear_combination c ^ 2 * (x⁻¹) ^ 3 * hp3
    · linear_combination c * (x⁻¹) ^ 3 * hp3
  let A := (p : ZMod (p ^ 3)) * ∑ k ∈ Icc 1 (p / 2), ((k : ZMod (p ^ 3))⁻¹) ^ 3
  have ha : T (2 * p - 4) + A = 2 * T (p - 3) := by
    unfold T A
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k hk => (term k hk).1
  have hb : (p : ZMod (p ^ 3)) * T (p - 3) = p * A := by
    unfold T A
    simp only [mul_sum]
    exact sum_congr rfl fun k hk => (term k hk).2
  have h3 : IsUnit (3 : ZMod (p ^ 3)) := small_unit hp (by decide : 0 < 3) (by omega) 3
  rw [← h3.mul_right_inj, mul_zero, cube_identity hp h, neg_mul, neg_eq_zero]
  change A = 0 ↔ _
  constructor
  · intro hz
    rw [hz, add_zero] at ha
    exact ⟨ha, by rw [hb, hz, mul_zero]⟩
  · rintro ⟨he, _⟩
    linear_combination ha - he

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a090496.lean#L23-L118 (via LTS Wiki)
-- Adapted to precision three and to the two even indices below.
lemma inv_prime_le (P : ℕ) [Fact P.Prime] (p : ℕ) (hp : p.Prime) :
    padicNorm P ((1 : ℚ) / p) ≤ P := by
  have hP1 : (1 : ℚ) ≤ P := by exact_mod_cast (Fact.out : P.Prime).one_lt.le
  rw [padicNorm.div, padicNorm.one]
  by_cases h : p = P
  · subst h
    rw [padicNorm.padicNorm_p_of_prime, one_div, inv_inv]
  · have h1 : padicNorm P p = 1 := (padicNorm.nat_eq_one_iff p).2
      (fun hd => h ((Nat.prime_dvd_prime_iff_eq (Fact.out) hp).1 hd).symm)
    rw [h1]
    norm_num
    exact_mod_cast hP1

lemma bern_norm_le (P : ℕ) [Fact P.Prime] (hP : P ≠ 2) (j : ℕ) :
    padicNorm P (bernoulli j) ≤ P := by
  have hP1 : (1 : ℚ) ≤ P := by exact_mod_cast (Fact.out : P.Prime).one_lt.le
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2 : m + m = 2 * m := by ring
    rw [h2]
    obtain ⟨T, hT⟩ := Bernoulli.vonStaudt_clausen m
    have hB : bernoulli (2 * m) = (T : ℚ) - ∑ p ∈ range (2 * m + 2) with
        p.Prime ∧ (p - 1) ∣ 2 * m, (1 : ℚ) / p := by
      rw [hT]
      ring
    rw [hB]
    refine le_trans padicNorm.sub (max_le ?_ ?_)
    · exact le_trans (padicNorm.of_int T) hP1
    · refine padicNorm.sum_le' ?_ (by positivity)
      intro p hp
      exact inv_prime_le P p (Finset.mem_filter.1 hp).2.1
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h2 : padicNorm P 2 = 1 := by
        have : ((2 : ℕ) : ℚ) = 2 := by norm_num
        rw [← this]
        exact (padicNorm.nat_eq_one_iff 2).2
          (fun hd => hP ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 hd))
      simp only [mul_zero, zero_add, bernoulli_one]
      rw [padicNorm.div, padicNorm.neg, padicNorm.one, h2]
      norm_num
      exact_mod_cast hP1
    · rw [bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega), padicNorm.zero]
      positivity

-- Keep one additional digit. The term with index k-2 needs the sharper bound.

lemma pow_norm (P : ℕ) [Fact P.Prime] (n : ℕ) :
    padicNorm P ((P : ℚ) ^ n) = ((P : ℚ)⁻¹) ^ n := by
  rw [IsAbsoluteValue.abv_pow (padicNorm P), padicNorm.padicNorm_p_of_prime]

lemma bern_integral (P j : ℕ) [Fact P.Prime] (he : Even j) (hn : ¬ P - 1 ∣ j) :
    padicNorm P (bernoulli j) ≤ 1 := by
  obtain ⟨k, hk⟩ := he
  rw [← two_mul] at hk
  subst j
  obtain ⟨T, hT⟩ := Bernoulli.vonStaudt_clausen k
  rw [show bernoulli (2 * k) = (T : ℚ) - ∑ q ∈ range (2 * k + 2) with
      q.Prime ∧ (q - 1) ∣ 2 * k, (1 : ℚ) / q by rw [hT]; ring]
  refine le_trans padicNorm.sub (max_le (padicNorm.of_int _) ?_)
  refine padicNorm.sum_le' ?_ (by norm_num)
  intro q hq
  obtain ⟨hpr, hd⟩ := (mem_filter.mp hq).2
  have heq : ¬ P ∣ q := by
    intro hdvd
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out : P.Prime) hpr).mp hdvd
    subst q
    exact hn hd
  rw [padicNorm.div, padicNorm.one, (padicNorm.nat_eq_one_iff q).mpr heq, div_one]

lemma term_le (P k i : ℕ) [Fact P.Prime] (hP : P ≠ 2) (hk1 : ¬ P ∣ k + 1) (he : Even k)
    (hn : ¬ P - 1 ∣ k - 2) (hi : i + 2 ≤ k) :
    padicNorm P (bernoulli i * ((k + 1).choose i : ℚ) * (P : ℚ) ^ (k + 1 - i) / ((k : ℚ) + 1))
      ≤ ((P : ℚ) ^ 3)⁻¹ := by
  have hP1 : (1 : ℚ) ≤ P := by exact_mod_cast (Fact.out : P.Prime).one_lt.le
  have hPpos : (0 : ℚ) < P := by linarith
  have hden : padicNorm P ((k : ℚ) + 1) = 1 := by
    have := (padicNorm.nat_eq_one_iff (p := P) (k + 1)).mpr hk1
    exact_mod_cast this
  rw [padicNorm.div, hden, div_one, padicNorm.mul, padicNorm.mul, pow_norm]
  have h2 : padicNorm P (((k + 1).choose i : ℕ) : ℚ) ≤ 1 := padicNorm.of_nat _
  have h0 := padicNorm.nonneg (p := P) (bernoulli i)
  have h0' := padicNorm.nonneg (p := P) (((k + 1).choose i : ℕ) : ℚ)
  by_cases hi2 : i = k - 2
  · have h1 := bern_integral P (k - 2) (by obtain ⟨t, ht⟩ := he; exact ⟨t - 1, by omega⟩) hn
    subst i
    rw [show k + 1 - (k - 2) = 3 by omega, inv_pow]
    simpa using mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 h0' zero_le_one)
      (by positivity : 0 ≤ ((P : ℚ) ^ 3)⁻¹)
  have h1 := bern_norm_le P hP i
  have h3 : ((P : ℚ)⁻¹) ^ (k + 1 - i) ≤ ((P : ℚ)⁻¹) ^ 4 :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hP1) (by omega)
  calc padicNorm P (bernoulli i) * padicNorm P (((k + 1).choose i : ℕ) : ℚ) * ((P : ℚ)⁻¹) ^ (k + 1 - i)
      ≤ (P : ℚ) * 1 * ((P : ℚ)⁻¹) ^ 4 := by gcongr
    _ = ((P : ℚ) ^ 3)⁻¹ := by field_simp

lemma faulhaber_mod (P k : ℕ) [Fact P.Prime] (hP : P ≠ 2) (hk : Even k) (hk4 : 4 ≤ k)
    (hk1 : ¬ P ∣ k + 1) (hn : ¬ P - 1 ∣ k - 2) :
    padicNorm P ((∑ i ∈ range P, (i : ℚ) ^ k) - P * bernoulli k) ≤ ((P : ℚ) ^ 3)⁻¹ := by
  rw [sum_range_pow, Finset.sum_range_succ]
  have hlast : bernoulli k * (((k + 1).choose k : ℕ) : ℚ) * (P : ℚ) ^ (k + 1 - k) / ((k : ℚ) + 1)
      = P * bernoulli k := by
    rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left]
    have : (k : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  rw [hlast, add_sub_cancel_right]
  refine padicNorm.sum_le' ?_ (by positivity)
  intro i hi
  rw [Finset.mem_range] at hi
  rcases (show i = k - 1 ∨ i + 2 ≤ k by omega) with h | h
  · subst h
    have hodd : Odd (k - 1) := by
      obtain ⟨m, hm⟩ := hk
      exact ⟨m - 1, by omega⟩
    rw [bernoulli_eq_zero_of_odd hodd (by omega)]
    simp
  · exact term_le P k i hP hk1 hk hn h

lemma faulhaber_cast (p n : ℕ) [Fact p.Prime] (hp : 7 ≤ p) (he : Even n) (hn : 4 ≤ n)
    (hu : ¬ p ∣ n + 1) (hd : ¬ p - 1 ∣ n - 2) :
    ((bernoulli n).den : ZMod (p ^ 3)) * (∑ i ∈ Ico 1 p, (i : ZMod (p ^ 3)) ^ n) =
      p * (bernoulli n).num := by
  let s : ℤ := ∑ i ∈ range p, (i : ℤ) ^ n
  have hs : (s : ℚ) = ∑ i ∈ range p, (i : ℚ) ^ n := by simp [s]
  have h := faulhaber_mod p n (by omega) he hn hu hd
  rw [← hs] at h
  have hv : (↑(p ^ 3 : ℕ) : ℤ) ∣ (bernoulli n).den * s - (p : ℤ) * (bernoulli n).num := by
    rw [padicNorm.dvd_iff_norm_le, zpow_neg, zpow_natCast]
    push_cast
    rw [show ((bernoulli n).den : ℚ) * s - p * (bernoulli n).num =
        (bernoulli n).den * (s - p * bernoulli n) by
      rw [mul_sub, mul_left_comm _ (p : ℚ), mul_comm _ (bernoulli n), Rat.mul_den_eq_num]]
    rw [padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat _)).trans h
  have hmod := (CharP.intCast_eq_zero_iff (ZMod (p ^ 3)) (p ^ 3) _).mpr hv
  have hs' : (s : ZMod (p ^ 3)) = ∑ i ∈ Ico 1 p, (i : ZMod (p ^ 3)) ^ n := by
    simp only [s, Int.cast_sum, Int.cast_pow, Int.cast_natCast]
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < p)]
    simp [show n ≠ 0 by omega]
  push_cast at hmod
  rw [hs', sub_eq_zero] at hmod
  exact hmod

lemma bern_unit (p n : ℕ) [hp : Fact p.Prime] (he : Even n) (hd : ¬ p - 1 ∣ n) :
    IsUnit ((bernoulli n).den : ZMod (p ^ 3)) := by
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm]
  apply Nat.Coprime.pow_left
  rw [hp.out.coprime_iff_not_dvd]
  intro hv
  have ha := bern_integral p n he hd
  have hb := (padicNorm.nat_lt_one_iff (p := p) _).mpr hv
  have hc := lt_of_le_of_lt (mul_le_of_le_one_left (padicNorm.nonneg _) ha) hb
  rw [← padicNorm.mul, Rat.mul_den_eq_num, padicNorm.int_lt_one_iff, Int.ofNat_dvd_left] at hc
  have hg := Nat.dvd_gcd hc hv
  rw [(bernoulli n).reduced.gcd_eq_one] at hg
  exact hp.out.not_dvd_one hg

/-- At a zero of the original sum, pT vanishes. This removes the correction
from w = 2^(n+2) in power_relation and gives 6p B_n = nT modulo p³. -/
lemma bern_info {p n : ℕ} (hp : p.Prime) (h : 7 ≤ p) (hn : 4 ≤ n) (he : Even n)
    (hd : p - 1 ∣ n + 2) (hu : ¬ p ∣ n + 1)
    (hun : ¬ p ∣ n) :
    let T := (p : ZMod (p ^ 3)) * ∑ k ∈ Icc 1 (p / 2), (k : ZMod (p ^ 3)) ^ (n - 1)
    let N := ((bernoulli n).num : ZMod (p ^ 3))
    let D := ((bernoulli n).den : ZMod (p ^ 3))
    IsUnit D ∧ (((p : ZMod (p ^ 3)) * T = 0 ↔ (p : ZMod (p ^ 3)) ^ 2 * N = 0) ∧
      ((p : ZMod (p ^ 3)) * T = 0 → 6 * p * N = n * D * T)) := by
  intro T N D
  have : Fact p.Prime := ⟨hp⟩
  have hd' : ¬ p - 1 ∣ n - 2 := by
    intro hy
    have := Nat.dvd_sub hd hy
    rw [show n + 2 - (n - 2) = 4 by omega] at this
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 4) (by omega) this
  have hd'' : ¬ p - 1 ∣ n := by
    intro hy
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega) ((Nat.dvd_add_right hy).mp hd)
  have hD : IsUnit D := bern_unit p n he hd''
  refine ⟨hD, ?_⟩
  have hz : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  obtain ⟨c, hc⟩ := fermat_lift hp (by decide : 0 < 2) (by omega) hd
  push_cast at hc
  have hh : 2 * (4 - (1 + (p : ZMod (p ^ 3)) * c)) * (p * N) = n * D * ((1 + p * c) * T) := by
    rw [← hc]
    unfold N D T
    rw [← faulhaber_cast p n h he hn hu hd']
    linear_combination ((bernoulli n).den : ZMod (p ^ 3)) * power_relation hp h hn he hd
  have aux : (p : ZMod (p ^ 3)) * T = 0 ↔ (p : ZMod (p ^ 3)) ^ 2 * N = 0 := by
    constructor
    · intro ht
      have h6 : IsUnit (6 : ZMod (p ^ 3)) := small_unit hp (by decide : 0 < 6) h 3
      apply h6.mul_left_cancel
      linear_combination (p : ZMod (p ^ 3)) * hh + 2 * c * N * hz + n * D * (1 + p * c) * ht
    · intro hN
      have hv : IsUnit (n : ZMod (p ^ 3)) := (ZMod.isUnit_iff_coprime _ _).mpr
        ((hp.coprime_iff_not_dvd.mpr hun).symm.pow_right 3)
      have hw : IsUnit (1 + (p : ZMod (p ^ 3)) * c) := by
        rw [← hc]
        exact (show IsUnit (2 : ZMod (p ^ 3)) from small_unit hp (by decide : 0 < 2)
          (by omega) 3).pow _
      apply ((hv.mul hD).mul hw).mul_left_cancel
      linear_combination 2 * (4 - (1 + (p : ZMod (p ^ 3)) * c)) * hN - (p : ZMod (p ^ 3)) * hh
  refine ⟨aux, fun ht => ?_⟩
  linear_combination hh + 2 * c * (aux.mp ht) + n * D * c * ht

lemma cancel_p_sq {p : ℕ} (hp : p.Prime) (x : ℤ) :
    (p : ZMod (p ^ 3)) ^ 2 * x = 0 ↔ (p : ℤ) ∣ x := by
  have hh := CharP.intCast_eq_zero_iff (ZMod (p ^ 3)) (p ^ 3) ((p : ℤ) ^ 2 * x)
  push_cast at hh
  have := hp.pos
  rw [hh, show (p : ℤ) ^ 3 = p ^ 2 * p by ring]
  exact mul_dvd_mul_iff_left (by positivity : (p : ℤ) ^ 2 ≠ 0)

lemma digits {p : ℕ} (hp : p.Prime) (x y : ℚ)
    (hx : (p : ℤ) ∣ x.num) (hy : (p : ℤ) ∣ y.num) :
    (8 : ZMod (p ^ 3)) * p * x.num * y.den = 3 * p * y.num * x.den ↔
    (8 : ZMod p) * ↑(x.num / p) * y.den = (3 : ZMod p) * ↑(y.num / p) * x.den := by
  let z : ℤ := 8 * (x.num / p) * y.den - 3 * (y.num / p) * x.den
  have eq : (p : ℤ) ^ 2 * z = 8 * p * x.num * y.den - 3 * p * y.num * x.den := by
    unfold z
    linear_combination 8 * (p : ℤ) * y.den * Int.mul_ediv_cancel' hx -
      3 * (p : ℤ) * x.den * Int.mul_ediv_cancel' hy
  have he := congrArg (Int.cast : ℤ → ZMod (p ^ 3)) eq
  push_cast at he
  rw [← sub_eq_zero, ← he, cancel_p_sq hp, ← CharP.intCast_eq_zero_iff (ZMod p) p z]
  unfold z
  push_cast
  exact sub_eq_zero

lemma second_zero {p : ℕ} (hp : p.Prime) (x : ℤ) :
    (p : ZMod (p ^ 3)) * x = 0 ↔ (p : ℤ) ^ 2 ∣ x := by
  have hh := CharP.intCast_eq_zero_iff (ZMod (p ^ 3)) (p ^ 3) ((p : ℤ) * x)
  push_cast at hh
  rw [hh, show (p : ℤ) ^ 3 = p * p ^ 2 by ring]
  have hpos := hp.pos
  exact mul_dvd_mul_iff_left (by positivity : (p : ℤ) ≠ 0)

/-- Exact low-index Bernoulli criterion. The factors p and p² in the ring
modulo p³ express congruences modulo p² and p respectively. -/
lemma bernoulli_test {p : ℕ} (hp : p.Prime) (h : 7 ≤ p) :
    let x := bernoulli (p - 3)
    let y := bernoulli (2 * p - 4)
    (∑ j ∈ Ico 1 p, ((j : ZMod (p ^ 3))⁻¹) ^ 2) = 0 ↔
      IsUnit (x.den : ZMod (p ^ 3)) ∧
      (p : ZMod (p ^ 3)) ^ 2 * x.num = 0 ∧ (p : ZMod (p ^ 3)) ^ 2 * y.num = 0 ∧
      (8 : ZMod (p ^ 3)) * p * x.num * y.den = 3 * p * y.num * x.den := by
  intro x y
  let T := fun n : ℕ => (p : ZMod (p ^ 3)) * ∑ k ∈ Icc 1 (p / 2), (k : ZMod (p ^ 3)) ^ (n - 1)
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hu : ¬ p ∣ 2 * p - 4 + 1 := by
    intro hd
    have := Nat.dvd_sub (dvd_mul_left p 2) hd
    rw [show 2 * p - (2 * p - 4 + 1) = 3 by omega] at this
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega) this
  have hv : ¬ p ∣ 2 * p - 4 := by
    intro hd
    have := Nat.dvd_sub (dvd_mul_left p 2) hd
    rw [show 2 * p - (2 * p - 4) = 4 by omega] at this
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 4) (by omega) this
  obtain ⟨hux, hx, ex⟩ := bern_info (n := p - 3) hp h (by omega) ⟨p / 2 - 1, by omega⟩
    ⟨1, by omega⟩ (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  obtain ⟨huy, hy, ey⟩ := bern_info (n := 2 * p - 4) hp h (by omega) ⟨p - 2, by omega⟩
    ⟨2, by omega⟩ hu hv
  -- Substituting n = p - 3 and n = 2p - 4 gives factors -3 and -4.
  -- At a zero the second half sum is twice the first, hence the weights 8 and 3.
  have key (ht : (p : ZMod (p ^ 3)) * T (p - 3) = 0) (ht' : (p : ZMod (p ^ 3)) * T (2 * p - 4) = 0) :
      6 * (8 * (p : ZMod (p ^ 3)) * x.num * y.den - 3 * p * y.num * x.den) =
        12 * (x.den : ZMod (p ^ 3)) * y.den * (T (2 * p - 4) - 2 * T (p - 3)) := by
    specialize ex ht
    specialize ey ht'
    change 6 * (p : ZMod (p ^ 3)) * x.num = ↑(p - 3 : ℕ) * x.den * T (p - 3) at ex
    change 6 * (p : ZMod (p ^ 3)) * y.num = ↑(2 * p - 4 : ℕ) * y.den * T (2 * p - 4) at ey
    rw [Nat.cast_sub (show 3 ≤ p by omega), Nat.cast_ofNat] at ex
    rw [Nat.cast_sub (show 4 ≤ 2 * p by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at ey
    linear_combination 8 * (y.den : ZMod (p ^ 3)) * ex - 3 * (x.den : ZMod (p ^ 3)) * ey +
      8 * (x.den : ZMod (p ^ 3)) * y.den * ht - 6 * (x.den : ZMod (p ^ 3)) * y.den * ht'
  have h6 : IsUnit (6 : ZMod (p ^ 3)) := small_unit hp (by decide : 0 < 6) h 3
  have h2 : IsUnit (2 : ZMod (p ^ 3)) := small_unit hp (by decide : 0 < 2) (by omega) 3
  have hpair := lift_pair hp h
  dsimp only at hpair
  rw [hpair]
  constructor
  · rintro ⟨he, ht⟩
    change T (2 * p - 4) = 2 * T (p - 3) at he
    change (p : ZMod (p ^ 3)) * T (p - 3) = 0 at ht
    have ht' : (p : ZMod (p ^ 3)) * T (2 * p - 4) = 0 := by rw [he, mul_left_comm, ht, mul_zero]
    refine ⟨hux, hx.mp ht, hy.mp ht', ?_⟩
    apply sub_eq_zero.mp
    apply h6.mul_left_cancel
    rw [key ht ht', he, sub_self, mul_zero, mul_zero]
  · rintro ⟨_, hx', hy', he⟩
    have ht := hx.mpr hx'
    have hh := key ht (hy.mpr hy')
    rw [he, sub_self, mul_zero, eq_comm] at hh
    have h12 : IsUnit (12 : ZMod (p ^ 3)) := by convert h6.mul h2 using 1; norm_num
    refine ⟨sub_eq_zero.mp (((h12.mul hux).mul huy).mul_left_cancel ?_), ht⟩
    rw [mul_zero]
    exact hh

/-- The extra factor of p needed for a zero is equivalent to equality
of these weighted digits in the prime field. -/
lemma digit_test {p : ℕ} (hp : p.Prime) (h : 7 ≤ p) :
    let x := bernoulli (p - 3)
    let y := bernoulli (2 * p - 4)
    (∑ j ∈ Ico 1 p, ((j : ZMod (p ^ 3))⁻¹) ^ 2) = 0 ↔
      (p : ℤ) ∣ x.num ∧ (p : ℤ) ∣ y.num ∧
      (8 : ZMod p) * ↑(x.num / p) * y.den = (3 : ZMod p) * ↑(y.num / p) * x.den := by
  intro x y
  have H := bernoulli_test hp h
  dsimp only at H
  rw [H, cancel_p_sq hp, cancel_p_sq hp]
  constructor
  · rintro ⟨_, hx, hy, he⟩
    exact ⟨hx, hy, (digits hp x y hx hy).mp he⟩
  · rintro ⟨hx, hy, he⟩
    have : Fact p.Prime := ⟨hp⟩
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    exact ⟨bern_unit p (p - 3) ⟨p / 2 - 1, by omega⟩ (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),
      hx, hy, (digits hp x y hx hy).mpr he⟩

-- Evaluate a product at a square-zero shift. Only its linear term survives.
lemma shifted {p : ℕ} (hp : p.Prime)
    (he : (∑ k ∈ Icc 1 (p / 2), ((k : ZMod (p ^ 2))⁻¹) ^ 3) = 0) :
    (∏ k ∈ Icc 1 (p / 2), ((k : ZMod (p ^ 2 * p ^ 2)) ^ 3 + ↑(p ^ 2 : ℕ))) =
      ∏ k ∈ Icc 1 (p / 2), (k : ZMod (p ^ 2 * p ^ 2)) ^ 3 := by
  let m := p ^ 2
  let f := ZMod.castHom (dvd_mul_right m m) (ZMod m)
  have lift (x y : ZMod (m * m)) (h : f x = f y) :
      (m : ZMod (m * m)) * x = m * y := by
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [← sub_eq_zero, ← mul_sub]
    have hz : f (x - y) = 0 := by rw [map_sub, h, sub_self]
    generalize x - y = z at *
    rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff] at hz
    rw [← ZMod.natCast_zmod_val z, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact Nat.mul_dvd_mul_left m hz
  let g := fun k : ℕ => (((k : ZMod m)⁻¹) ^ 3).val
  have exp (s : Finset ℕ) :
      ∏ k ∈ s, (1 + (m : ZMod (m * m)) * g k) = 1 + m * ∑ k ∈ s, (g k : ZMod (m * m)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha, ih]
      have hzero : (m : ZMod (m * m)) * m = 0 := by rw [← Nat.cast_mul, ZMod.natCast_self]
      linear_combination ↑(g a) * (∑ k ∈ s, (g k : ZMod (m * m))) * hzero
  have hs : (m : ZMod (m * m)) * (∑ k ∈ Icc 1 (p / 2), (g k : ZMod (m * m))) = 0 := by
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [← mul_zero (m : ZMod (m * m))]
    apply lift
    rw [map_sum, map_zero]
    simp only [map_natCast, g, ZMod.natCast_zmod_val]
    exact he
  calc
    _ = ∏ k ∈ Icc 1 (p / 2), (k : ZMod (m * m)) ^ 3 * (1 + m * g k) := by
      refine prod_congr rfl fun k hk => ?_
      rw [mem_Icc] at hk
      have : NeZero p := ⟨hp.ne_zero⟩
      have hu := small_unit hp hk.1 (show k < p by omega) 2
      rw [mul_add, mul_one, mul_left_comm ((k : ZMod (m * m)) ^ 3), add_right_inj]
      conv_lhs => rw [← mul_one (m : ZMod (m * m))]
      apply lift
      rw [map_one, map_mul, map_pow, map_natCast, map_natCast]
      simp only [g, ZMod.natCast_zmod_val, ← mul_pow, ZMod.mul_inv_of_unit _ hu, one_pow]
    _ = _ := by rw [prod_mul_distrib, exp, hs, add_zero, mul_one]

-- A product tree of depth d computes one block of 2^d consecutive factors.
lemma blocks (n d m : ℕ) (g : ℕ → ℕ) :
    let b := Nat.rec (motive := fun _ => ℕ → ℕ) g
      (fun _ f i => Nat.mod (Nat.mul (f (Nat.mul 2 i)) (f (Nat.add (Nat.mul 2 i) 1))) m) d
    (∏ i ∈ range n, (b i : ZMod m)) = ∏ j ∈ range (n * 2 ^ d), (g j : ZMod m) := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    let f := Nat.rec (motive := fun _ => ℕ → ℕ) g
      (fun _ f i => Nat.mod (Nat.mul (f (Nat.mul 2 i)) (f (Nat.add (Nat.mul 2 i) 1))) m) d
    rw [show n * 2 ^ (d + 1) = n * 2 * 2 ^ d by ring, ← ih]
    change (∏ i ∈ range n, (↑(f (2 * i) * f (2 * i + 1) % m) : ZMod m)) =
      ∏ j ∈ range (n * 2), (f j : ZMod m)
    induction n with
    | zero => simp
    | succ n hn =>
      rw [prod_range_succ, hn, Nat.succ_mul n 2, prod_range_succ, prod_range_succ, mul_comm 2 n,
        ZMod.natCast_mod, Nat.cast_mul, mul_assoc]

/-- Pad the last block with factors of one. The two products have shifts p² and zero. -/
lemma cert {p d n : ℕ} (hp : p.Prime) (hlen : p / 2 ≤ n * 2 ^ d)
    (he : (∑ k ∈ Icc 1 (p / 2), ((k : ZMod (p ^ 2))⁻¹) ^ 3) = 0) :
    let m := p ^ 2 * p ^ 2
    let b := fun t : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun i => if i < p / 2 then Nat.add (Nat.pow (Nat.add i 1) 3) t else 1)
      (fun _ f i => Nat.mod (Nat.mul (f (Nat.mul 2 i)) (f (Nat.add (Nat.mul 2 i) 1))) m) d
    (∏ i ∈ range n, (b (p ^ 2) i : ZMod m)) = ∏ i ∈ range n, (b 0 i : ZMod m) := by
  intro m b
  have eval (t : ℕ) : (∏ i ∈ range n, (b t i : ZMod m)) =
      ∏ k ∈ Icc 1 (p / 2), ((k : ZMod m) ^ 3 + ↑t) := by
    let g := fun i : ℕ => if i < p / 2 then (i + 1) ^ 3 + t else 1
    refine (blocks n d m g).trans ?_
    rw [← prod_subset (range_mono hlen) (by
      intro i _ hi
      simp only [mem_range] at hi
      simp [g, hi])]
    rw [show Icc 1 (p / 2) = Ico 1 (p / 2 + 1) by ext; simp, prod_Ico_eq_prod_range,
      Nat.add_sub_cancel]
    refine prod_congr rfl fun i hi => ?_
    simp [g, mem_range.mp hi, add_comm 1 i]
  rw [eval, eval]
  simpa only [Nat.cast_zero, add_zero] using shifted hp he

-- Combine checked block residues using a short natural-number product.
lemma combine {m n : ℕ} (a b : ℕ → ℕ) (u v : List ℕ)
    (ht : ∀ i < n, a i = u.getD i 0 ∧ b i = v.getD i 0)
    (h : (∏ i ∈ range n, (a i : ZMod m)) = ∏ i ∈ range n, (b i : ZMod m)) :
    let fold := fun w : List ℕ => Nat.rec (motive := fun _ => ℕ) 1
      (fun i r => r * w.getD i 0) n
    fold u % m = fold v % m := by
  intro fold
  have prod (w : List ℕ) : (fold w : ZMod m) = ∏ i ∈ range n, (w.getD i 0 : ZMod m) := by
    unfold fold
    clear h ht
    induction n with
    | zero => simp
    | succ n ih => rw [prod_range_succ, ← ih, ← Nat.cast_mul]
  rw [← ZMod.natCast_eq_natCast_iff', prod, prod]
  exact (prod_congr rfl fun i hi => congrArg (Nat.cast : ℕ → ZMod m)
    (ht i (mem_range.mp hi)).1.symm).trans
    (h.trans (prod_congr rfl fun i hi => congrArg (Nat.cast : ℕ → ZMod m)
      (ht i (mem_range.mp hi)).2))

-- Each list records the residues of consecutive blocks of 16384 factors.
-- The kernel checks each pair of entries against the product tree, then
-- checks that the two totals differ modulo p⁴.
set_option maxHeartbeats 80000000 in
lemma exceptional_16843 (hp : Nat.Prime 16843) :
    (∑ k ∈ Icc (1 : ℕ) (16843 / 2), ((k : ZMod (16843 ^ 2))⁻¹) ^ 3) ≠ 0 := by
  intro he
  let u : List ℕ := [63175349726170268]
  let v : List ℕ := [15542129596202585]
  let m := 16843 ^ 2 * 16843 ^ 2
  let b := fun t : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun i => if i < 16843 / 2 then Nat.add (Nat.pow (Nat.add i 1) 3) t else 1)
    (fun _ f i => Nat.mod (Nat.mul (f (Nat.mul 2 i)) (f (Nat.add (Nat.mul 2 i) 1))) m) 14
  have h := cert (n := 1) (d := 14) hp (by decide) he
  let fold := fun w : List ℕ => Nat.rec (motive := fun _ => ℕ) 1
      (fun i r => r * w.getD i 0) 1
  have hn : fold u % (16843 ^ 2 * 16843 ^ 2) ≠ fold v % (16843 ^ 2 * 16843 ^ 2) := by decide +kernel
  apply hn
  refine combine (m := m) (n := 1) (b (16843 ^ 2)) (b 0) u v ?_ h
  clear h hn he hp
  intro i hi
  interval_cases i
  decide +kernel

set_option maxHeartbeats 80000000 in
lemma exceptional_2124679 (hp : Nat.Prime 2124679) :
    (∑ k ∈ Icc (1 : ℕ) (2124679 / 2), ((k : ZMod (2124679 ^ 2))⁻¹) ^ 3) ≠ 0 := by
  intro he
  let u : List ℕ := [17418040327246271481220496, 3482657667832157082491181, 15108683662915627749875033,
      10749041475687052436162393, 3192867685534754331519562, 11924796987193211775112679,
      7926252409876607768631015, 3659092465220513415521964, 2311510575985309326831784,
      17130517132925303812803292, 17407880684913472587612090, 11696556769014580335395614,
      20252067572068622511185538, 16931922782648435380361469, 12425260747983795523713274,
      1106911958122071861814443, 17710612692906027282348885, 6837761229730232761465626,
      7850656569317155070733542, 5826414733501836941540260, 16154231165144794482270171,
      4284490763899488988503476, 14935476143910997909844964, 627169553719279179697662,
      16557101479408299312408010, 4882564035581888485414754, 16044761539777556596782688,
      1042301252934387407149189, 16064229938136433849584773, 4085849133552194598453872,
      6072100621331413925243814, 1555320577371737388316600, 1152450330916204581218373,
      1251203438327653162961021, 16666743682241410170236227, 19056135085197235576794552,
      17847620683280303208350598, 4954576000602100719283543, 3155928975956595091505432,
      8874879378786346017658067, 16534493379888523559057837, 15774931535497362621209781,
      11905661206819378066775718, 15315004970907151373199050, 16383457740879388889823561,
      14576421787954241637664080, 2757348886468277126547801, 7518719185060994566129963,
      19764379020062274197277694, 11021075071474742514823894, 13099119040347669693337944,
      2283625236579320279163909, 4448263176123169809062245, 12445386971571564432918579,
      6117613851941299798998339, 7712963705227226725146420, 5861944259944271664327743,
      10330786524461720891807084, 14634275160909420561981025, 5393761224794091393244630,
      14773447223158121779194706, 16780662013556056355166283, 14215477375642459351292172,
      1582171370287137805481679, 15989965525966836059788002]
  let v : List ℕ := [6882531258672645843158669, 17090189965434646114709312, 4959948237053349976533280,
      1814777812922681764163529, 4966107377808050710221238, 11282814301918764225236990,
      10709492300920559920505542, 807162102137748386297591, 449090008805684647987331,
      3650504558220829197154693, 6471664131576188407359409, 8535660052255610770650844,
      19398545115358235046848947, 14701747223770081704728057, 17828399811610825261204913,
      1235123131181056304460478, 19300724452150972905141353, 10626955802208532049128605,
      3111987433458500021647971, 8095559306530068477890485, 8314451121465549628666220,
      16812303803202587852587436, 15892189781778058371613077, 4268589394898468196171049,
      16202821885874368668346846, 20114072620186061708467922, 9496702151701744416085588,
      13820613115973652337331073, 519646501854598860645719, 19851093339334073692600490,
      18663684799248842196395460, 10270419496705333046773105, 7576842200131624856889458,
      20295626315804466608256707, 14460756514982756491199381, 14476733834291526793835553,
      17949548747029302390144890, 13730810733249011560546647, 5220636831415322005808320,
      6069715931254896775207642, 17792598564282567918409497, 6520237243639739798424173,
      4996751986888270475539699, 10664344618229390831228174, 1856582155811129951739805,
      9105473642313147870849336, 250853457961122156128466, 6310565063301628675488053,
      18619878797175022689777618, 12003526821188721085394759, 8138560335944810581081230,
      18770858546925876102479283, 13190474246330196586525312, 5677614518160275820793458,
      11527527022577563356572127, 6470292894859718336951854, 8813554173436973050336627,
      17095970729017646958786862, 469794945375223847948095, 1437546935140035453475358,
      2519289542660285339464079, 14060803549776621345905943, 4690780623885909118300074,
      12451626757598803679579502, 9598871068011074078729162]
  let m := 2124679 ^ 2 * 2124679 ^ 2
  let b := fun t : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun i => if i < 2124679 / 2 then Nat.add (Nat.pow (Nat.add i 1) 3) t else 1)
    (fun _ f i => Nat.mod (Nat.mul (f (Nat.mul 2 i)) (f (Nat.add (Nat.mul 2 i) 1))) m) 14
  have h := cert (n := 65) (d := 14) hp (by decide) he
  let fold := fun w : List ℕ => Nat.rec (motive := fun _ => ℕ) 1
      (fun i r => r * w.getD i 0) 65
  have hn : fold u % (2124679 ^ 2 * 2124679 ^ 2) ≠ fold v % (2124679 ^ 2 * 2124679 ^ 2) := by decide +kernel
  apply hn
  refine combine (m := m) (n := 65) (b (2124679 ^ 2)) (b 0) u v ?_ h
  clear h hn he hp
  intro i hi
  interval_cases i <;> decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a263429_R1_H2_R1.H2 := by
  intro h₁ h₂ p hp h hr hz
  by_cases ha : p = 16843
  · subst p
    exact exceptional_16843 hp ((cube_test hp h).mp hz)
  by_cases hb : p = 2124679
  · subst p
    exact exceptional_2124679 hp ((cube_test hp h).mp hz)
  let x := bernoulli (p - 3)
  let y := bernoulli (2 * p - 4)
  by_cases hd : (p : ℤ) ^ 2 ∣ x.num
  · obtain ⟨hu, _, _, he⟩ := (bernoulli_test hp h).mp hz
    apply h₁ p hp h hr ha hb hd
    apply (second_zero hp y.num).mp
    have h3 : IsUnit (3 : ZMod (p ^ 3)) := small_unit hp (by decide : 0 < 3) (by omega) 3
    apply (h3.mul hu).mul_left_cancel
    have hzero := (second_zero hp x.num).mpr hd
    change (8 : ZMod (p ^ 3)) * p * x.num * y.den = 3 * p * y.num * x.den at he
    linear_combination 8 * (y.den : ZMod (p ^ 3)) * hzero - he
  · obtain ⟨hx', hy', he'⟩ := (digit_test hp h).mp hz
    exact h₂ p hp h hr ha hb hx' hy' hd he'

end OMA.R_oeis_a263429_R1_H2_R1_H2_R1

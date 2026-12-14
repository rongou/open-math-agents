import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R3
import Mathlib

-- Credit: @mattdax
/-!
# Reducing the finite singular-series test to two ordinary odd prefixes

The original integer test depends on every even input below 10^24.
Only two fixed odd-prefix sums remain, with no exclusions depending on
the input, no giant integer powers and no divisibility constraints on it.

Use b(d) = μ(d)/φ(d) on odd d, zero on even d. The merged reduction by
@zianyan233 supplies remove_factors, parity_difference, size_relation and
weight_box. In the nonnegative convolution removing the factors of m,
replace log d by the sum of log p over prime factors outside m. This
weight ignores the entire support of the nonnegative factor. Consequently
the new inner sum at y is

  F(y) - ∑_{odd p | m} log p C_p(y),

where F(y) = -∑ b(j) log j and C_p(y) = -∑_{p | j} b(j), both for 1 ≤ j ≤ y.
Only y = D needs the full lower bound. All smaller y need nonnegativity.

For y < 3000, cap each C_p(y) at a common level v and charge at most
v log m for all omissions. The size relation bounds log m at the leading
cutoff. The 23 interval checks use lower endpoints for positive increments
and upper endpoints for negative ones. A separate four-interval test covers
small inner cutoffs. In particular finite_rows proves the exact integer test
unconditionally for 80000 < 2m < 1863000000.

For larger y, iterate C_p(y) = (A(y/p)+C_p(y/p))/(p-1) with floor division
and A(x) = ∑_{j ≤ x} b(j). The first hypothesis bounds A. Only six primes
need a surcharge over 2/1000. The second hypothesis bounds F from below.
The resulting margin of 1/200 absorbs both integer rounding errors.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R3_H3_R1

namespace GoldbachSingular

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Logarithm of the radical. In particular the sum of logs of the
distinct primes dividing an integer is at most its logarithm. -/
lemma radical_log (d : ℕ) :
    (∑ p ∈ d.primeFactors, Real.log p) = Real.log ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ) := by
  have hp (p : ℕ) (h : p ∈ d.primeFactors) : (p:ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors h).ne_zero
  rw [Nat.cast_prod, Real.log_prod hp]

lemma mass {m : ℕ} (hm : 0 < m) :
    (∑ p ∈ m.primeFactors.erase 2, Real.log p) ≤ Real.log m := by
  apply (sum_le_sum_of_subset_of_nonneg (erase_subset 2 m.primeFactors)
    (fun p _ _ => Real.log_natCast_nonneg p)).trans
  rw [radical_log]
  have hd := m.prod_primeFactors_dvd
  exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hd hm))
    (Nat.cast_le.mpr (Nat.le_of_dvd hm hd))

lemma support {m : ℕ} (hm : 0 < m) (c : ArithmeticFunction ℝ)
    (hc : ∀ r, r ≠ 0 → c r = (r.primeFactorsList.map (fun p : ℕ =>
      if p ∣ 2*m ∧ ¬p ∣ 2 then 1/((p:ℝ)-1) else 0)).prod)
    {r : ℕ} (hr : r ≠ 0) (hn : c r ≠ 0) : r.primeFactors ⊆ m.primeFactors.erase 2 := by
  intro p hp
  have hP := Nat.prime_of_mem_primeFactors hp
  have h : p ∣ 2*m ∧ ¬p ∣ 2 := by
    by_contra hh
    apply hn
    rw [hc r hr]
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨p, Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp, if_neg hh⟩
  exact mem_erase.mpr ⟨fun he => h.2 (by rw [he]), Nat.mem_primeFactors.mpr
    ⟨hP, (hP.dvd_mul.mp h.1).resolve_left h.2, hm.ne'⟩⟩

lemma missing_log (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    {d : ℕ} (hd : Squarefree d) :
    (∑ p ∈ d.primeFactors \ P, Real.log p) =
      Real.log d - ∑ p ∈ P, if p ∣ d then Real.log p else 0 := by
  have h : P.filter (· ∣ d) = d.primeFactors ∩ P := by
    ext p
    simp only [mem_filter, mem_inter, Nat.mem_primeFactors]
    exact ⟨fun h => ⟨⟨hp p h.1,h.2,hd.ne_zero⟩, h.1⟩, fun h => ⟨h.2,h.1.2.1⟩⟩
  have h' : d.primeFactors \ P = d.primeFactors \ (d.primeFactors ∩ P) := by
    ext p
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [← sum_filter, h, h', sum_sdiff_eq_sub inter_subset_left, radical_log,
    Nat.prod_primeFactors_of_squarefree hd]

/-- Remove from the logarithm every prime supported by the convolution factor. -/
lemma erase_support (P : Finset ℕ) (c b : ArithmeticFunction ℝ)
    (hs : ∀ r, r ≠ 0 → c r ≠ 0 → r.primeFactors ⊆ P) (D : ℕ) :
    (∑ d ∈ Ioc 0 D, (c*b) d * ∑ p ∈ d.primeFactors \ P, Real.log p) =
      ∑ r ∈ Ioc 0 D, c r *
        (∑ j ∈ Ioc 0 (D/r), b j * ∑ p ∈ j.primeFactors \ P, Real.log p) := by
  let w : ArithmeticFunction ℝ := ⟨fun d =>
    b d * ∑ p ∈ d.primeFactors \ P, Real.log p, by simp⟩
  change _ = ∑ r ∈ Ioc 0 D, c r * ∑ j ∈ Ioc 0 (D/r), w j
  rw [← sum_Ioc_mul_eq_sum_sum]
  apply sum_congr rfl
  intro d _
  simp only [mul_apply, sum_mul]
  refine sum_congr rfl fun ⟨a,e⟩ h => ?_
  obtain ⟨he,hd⟩ := Nat.mem_divisorsAntidiagonal.mp h
  change a*e = d at he
  have ha : a ≠ 0 := fun h => hd (by simpa [h] using he.symm)
  have he' : e ≠ 0 := fun h => hd (by simpa [h] using he.symm)
  by_cases hc : c a = 0
  · simp [hc]
  have hsub := hs a ha hc
  have hset : d.primeFactors \ P = e.primeFactors \ P := by
    rw [← he, Nat.primeFactors_mul ha he']
    ext p
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => ⟨h.1.resolve_left (fun h' => h.2 (hsub h')),h.2⟩,
      fun h => ⟨Or.inr h.1,h.2⟩⟩
  rw [hset, mul_assoc]
  rfl

end GoldbachSingular

namespace GoldbachSingular
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma masked_log (m D : ℕ) (f : ArithmeticFunction ℝ)
    (hf : ∀ d, f d = if d.Coprime (2*m) then (μ d : ℝ)/d.totient else 0) :
    (∑ d ∈ Ioc 0 D, f d * Real.log d) =
    ∑ d ∈ Ioc 0 D, f d * ∑ p ∈ d.primeFactors \ m.primeFactors.erase 2, Real.log p := by
  refine sum_congr rfl fun d _ => ?_
  by_cases hc : d.Coprime (2*m)
  · by_cases hs : Squarefree d
    · have h : d.primeFactors \ m.primeFactors.erase 2 = d.primeFactors := by
        ext p
        rw [mem_sdiff]
        refine ⟨And.left, fun hp => ⟨hp, fun h => ?_⟩⟩
        have h1 := hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
        have h2 := Nat.dvd_of_mem_primeFactors (mem_erase.mp h).2
        exact (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp h1 (dvd_mul_of_dvd_right h2 2)
      rw [h, radical_log, Nat.prod_primeFactors_of_squarefree hs]
    · have hz : μ d = 0 := not_ne_iff.mp (fun h => hs (moebius_ne_zero_iff_squarefree.mp h))
      simp [hf,hz]
  · simp [hf,hc]

lemma cost_identity (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (y : ℕ) (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0) :
    -(∑ j ∈ Ioc 0 y, b j * ∑ p ∈ j.primeFactors \ P, Real.log p) =
    -(∑ j ∈ Ioc 0 y, b j * Real.log j) -
      ∑ p ∈ P, Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)) := by
  have ht (p : ℕ) : Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)) =
      -(∑ j ∈ Ioc 0 y, Real.log p * (if p ∣ j then b j else 0)) := by
    rw [sum_filter, mul_neg, mul_sum]
  simp_rw [ht]
  rw [sum_neg_distrib, sub_neg_eq_add, sum_comm (s := P)]
  simp only [← sum_neg_distrib]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : Squarefree j
  · rw [missing_log P hp h, mul_sub, neg_sub, neg_add_eq_sub]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    split <;> ring
  · have hz : μ j = 0 := not_ne_iff.mp (fun h' => h (moebius_ne_zero_iff_squarefree.mp h'))
    simp [hb,hz]

/-- Factor the excluded primes out with a nonnegative convolution. The
coefficient at 1 supplies the lower bound. Each other term only requires
a nonnegative lower bound at its own (usually smaller) cutoff. -/
lemma transfer (m D : ℕ) (hm : 0 < m) (hD : 1 ≤ D)
    (b f c : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0)
    (hf : ∀ j, f j = if j.Coprime (2*m) then (μ j : ℝ)/j.totient else 0)
    (hc : ∀ r, r ≠ 0 → c r = (r.primeFactorsList.map (fun p : ℕ =>
      if p ∣ 2*m ∧ ¬p ∣ 2 then 1/((p:ℝ)-1) else 0)).prod)
    (hc0 : ∀ r, 0 ≤ c r) (hid : c*b = f)
    (L : ℝ) (h : ∀ y, 1 ≤ y → y ≤ D →
      (if y = D then L else 0) ≤ -(∑ j ∈ Ioc 0 y, b j * Real.log j) -
        ∑ p ∈ m.primeFactors.erase 2,
          Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j))) :
    L ≤ -(∑ j ∈ Ioc 0 D, f j * Real.log j) := by
  let P := m.primeFactors.erase 2
  let T := fun y : ℕ => -(∑ j ∈ Ioc 0 y, b j * ∑ p ∈ j.primeFactors \ P, Real.log p)
  have hp : ∀ p ∈ P, p.Prime := fun _ hh => Nat.prime_of_mem_primeFactors (mem_erase.mp hh).2
  have hx (y : ℕ) (hl : 1 ≤ y) (hu : y ≤ D) : (if y = D then L else 0) ≤ T y := by
    rw [show T y = _ from cost_identity P hp y b hb]
    exact h y hl hu
  rw [masked_log m D f hf, ← hid, erase_support P c b (fun _ hr hn => support hm c hc hr hn),
    ← sum_neg_distrib]
  simp_rw [← mul_neg]
  change L ≤ ∑ r ∈ Ioc 0 D, c r * T (D/r)
  have c1 : c 1 = 1 := by simp [hc]
  have ht : L ≤ c 1 * T (D/1) := by
    simpa [c1] using hx D hD le_rfl
  apply ht.trans
  rw [← add_sum_erase _ _ (mem_Ioc.mpr ⟨Nat.one_pos,hD⟩)]
  refine le_add_of_nonneg_right (sum_nonneg fun r hr => mul_nonneg (hc0 r) ?_)
  obtain ⟨hne,hr⟩ := mem_erase.mp hr
  obtain ⟨hr1,hrD⟩ := mem_Ioc.mp hr
  have hu : D/r < D := Nat.div_lt_self hD (by omega)
  have hl := Nat.div_pos hrD hr1
  simpa only [if_neg hu.ne] using hx (D/r) hl hu.le

end GoldbachSingular

namespace GoldbachSingular
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma odd_step {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0) (j : ℕ) :
    -b (p*j) = (b j - (if p ∣ j then b j else 0)) / ((p:ℝ)-1) := by
  by_cases hd : p ∣ j
  · have hz : μ (p*j) = 0 := by
      by_contra hn
      have hc := Nat.coprime_of_squarefree_mul (moebius_ne_zero_iff_squarefree.mp hn)
      exact hp.coprime_iff_not_dvd.mp hc hd
    simp [hb,hz,hd]
  · have hc := hp.coprime_iff_not_dvd.mpr hd
    have hc2 : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr
      (fun he => by have := Nat.le_of_dvd (by decide : 0 < 2) he; omega)
    have he : (p*j).Coprime 2 ↔ j.Coprime 2 := Nat.coprime_mul_iff_left.trans (and_iff_right hc2)
    simp only [hb, if_neg hd, sub_zero, he]
    simp only [isMultiplicative_moebius.map_mul_of_coprime hc, moebius_apply_prime hp, Int.cast_mul,
      Int.cast_neg, Int.cast_one, Nat.totient_mul hc, Nat.cast_mul, Nat.totient_prime hp,
      Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    split <;> simp only [div_eq_mul_inv, mul_inv_rev] <;> ring

/-- Cost of removing a prime, in terms of the unrestricted prefix one scale lower. -/
lemma cost_step (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0)
    (A C : ℕ → ℝ) (ha : ∀ y, A y = ∑ j ∈ Ioc 0 y, b j)
    (hc : ∀ y, C y = -(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)) (y : ℕ) :
    C y = (A (y/p) + C (y/p)) / ((p:ℝ)-1) := by
  have hbij : (∑ j ∈ Ioc 0 (y/p), b (p*j)) =
      ∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j := by
    refine sum_bij (fun j _ => p*j) ?_ ?_ ?_ (by intros; rfl)
    · intro j hj
      obtain ⟨hj,h⟩ := mem_Ioc.mp hj
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp.pos hj,
        by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp h⟩, dvd_mul_right p j⟩
    · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp.pos e
    · intro j hj
      obtain ⟨hj,hd⟩ := mem_filter.mp hj
      obtain ⟨hj,hu⟩ := mem_Ioc.mp hj
      exact ⟨j/p, mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hj hd) hp.pos,
        Nat.div_le_div_right hu⟩, Nat.mul_div_cancel' hd⟩
  rw [hc y, ← hbij, ← sum_neg_distrib, hc (y/p), ha, sum_filter, ← sub_eq_add_neg,
    ← sum_sub_distrib, sum_div]
  exact sum_congr rfl fun j _ => odd_step hp hp3 b hb j

end GoldbachSingular

namespace GoldbachSingular
open Finset ArithmeticFunction

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
lemma cap_table :
  let E : ℕ → ℕ := fun x : ℕ => if x < 3 then 1000 else if x < 5 then 500 else if x < 7 then 250
    else if x < 11 then 84 else (26:ℕ)
  let J : ℕ → ℕ := fun p : ℕ => 2 + (if p = 3 then 47 else if p = 5 then 10 else if p = 7 then 5
    else if p = 11 then 2 else if p = 13 then 1 else if p = 17 then 1 else (0:ℕ))
  let B : ℕ → ℕ → ℕ → ℕ → ℕ := fun (p q : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ : ℕ => (1000 : ℕ))
    (fun (_ : ℕ) (f : ℕ → ℕ) (t : ℕ) => (E (t/q) + f (t/q) + (p-2)) / (p-1))
  ((List.range' 3 26).all
    (fun (q : ℕ) => if q.Prime then @decide _ (Nat.decLe (B q q 11 3000) (J q)) else true)) = true ∧
    B 29 31 11 3000 ≤ 2 ∧ B 32 272 11 3000 ≤ 2 ∧ B 273 1000 11 3000 ≤ 2 := by
  decide +kernel

set_option maxHeartbeats 3500000 in
/-- A recursive integer upper bound for the cost of each omitted prime. The
recursion is evaluated at 3000. This single evaluation applies at every
larger cutoff because the ordinary prefix bound decreases in steps. -/
lemma cost_bound {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (A C : ℕ → ℝ)
    (h0 : C 0 = 0)
    (h : ∀ y, C y = (A (y/p)+C (y/p))/((p:ℝ)-1))
    (hA : ∀ x : ℕ, x < 333333334 →
      1000 * A x ≤ ((if x < 3 then 1000 else if x < 5 then 500 else if x < 7 then 250
        else if x < 11 then 84 else 26 : ℕ) : ℝ))
    {y : ℕ} (hl : 3000 ≤ y) (hu : y < 1000000000) :
    1000 * C y ≤ ((2 + (if p = 3 then 47 else if p = 5 then 10 else if p = 7 then 5
        else if p = 11 then 2 else if p = 13 then 1 else if p = 17 then 1 else 0) : ℕ) : ℝ) := by
  let E : ℕ → ℕ := fun x : ℕ => if x < 3 then 1000 else if x < 5 then 500 else if x < 7 then 250
    else if x < 11 then 84 else (26:ℕ)
  let J : ℕ → ℕ := fun p : ℕ => 2 + (if p = 3 then 47 else if p = 5 then 10 else if p = 7 then 5
    else if p = 11 then 2 else if p = 13 then 1 else if p = 17 then 1 else (0:ℕ))
  let B : ℕ → ℕ → ℕ → ℕ → ℕ := fun (p q : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ : ℕ => (1000 : ℕ))
    (fun (_ : ℕ) (f : ℕ → ℕ) (t : ℕ) => (E (t/q) + f (t/q) + (p-2)) / (p-1))
  have he (t x : ℕ) (ht : t ≤ x) : E x ≤ E t := by
    unfold E
    split_ifs <;> omega
  have he' (x : ℕ) : E x ≤ 1000 := he 0 x (Nat.zero_le _)
  have hx (u : ℕ) (hu : u < 1000000000) : u/p < 333333334 :=
    lt_of_le_of_lt (Nat.div_le_div_left hp3 (by decide : 0 < 3)) (by omega)
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp3
  have hpos : 0 < (p:ℝ)-1 := by linarith
  have hbase (u : ℕ) (hup : u < 1000000000) : 1000 * C u ≤ 1000 := by
    induction u using Nat.strong_induction_on with
    | h u ih =>
      rcases eq_or_ne u 0 with rfl | hne
      · norm_num [h0]
      have hd := Nat.div_lt_self (Nat.pos_of_ne_zero hne) (show 1 < p by omega)
      have hi := ih (u/p) hd (hd.trans hup)
      have ha : 1000 * A (u/p) ≤ 1000 := (hA _ (hx u hup)).trans
        (by exact_mod_cast he' (u/p))
      rw [h u, ← mul_div_assoc, div_le_iff₀ hpos]
      linarith
  have hout (r s : ℕ) (hr : 3 ≤ r) (hrp : r ≤ p) (hps : p ≤ s) (k t u : ℕ) (htu : t ≤ u) (hup : u < 1000000000) :
      1000 * C u ≤ (Nat.cast (B r s k t) : ℝ) := by
    induction k generalizing t u with
    | zero => exact (hbase u hup).trans_eq (by simp [B])
    | succ k ih =>
      have hd : t/s ≤ u/p := (Nat.div_le_div_right htu).trans (Nat.div_le_div_left hps hp.pos)
      have hi := ih _ _ hd ((Nat.div_le_self _ _).trans_lt hup)
      have ha : 1000 * A (u/p) ≤ (E (t/s):ℝ) :=
        (hA _ (hx u hup)).trans (Nat.cast_le.mpr (he _ _ hd))
      have hn : E (t/s) + B r s k (t/s) ≤ B r s (k+1) t * (p-1) := by
        refine le_trans ?_ (Nat.mul_le_mul_left (B r s (k+1) t) (Nat.sub_le_sub_right hrp 1))
        let a := E (t/s) + B r s k (t/s)
        change a ≤ (a+(r-2))/(r-1) * (r-1)
        have hm := Nat.mod_lt (a+(r-2)) (by omega : 0 < r-1)
        have hh := Nat.div_add_mod (a+(r-2)) (r-1)
        rw [Nat.mul_comm] at hh
        omega
      have hnr : (E (t/s):ℝ) + Nat.cast (B r s k (t/s)) ≤ (Nat.cast (B r s (k+1) t) : ℝ)*((p:ℝ)-1) := by
        have hm := (Nat.cast_le (α:=ℝ)).mpr hn
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one] at hm
        exact hm
      rw [h u, ← mul_div_assoc, div_le_iff₀ hpos, mul_add]
      exact (add_le_add ha hi).trans hnr
  change 1000 * C y ≤ (J p:ℝ)
  have check : ((List.range' 3 26).all
      (fun (q : ℕ) => if q.Prime then @decide _ (Nat.decLe (B q q 11 3000) (J q)) else true)) = true ∧
      B 29 31 11 3000 ≤ 2 ∧ B 32 272 11 3000 ≤ 2 ∧ B 273 1000 11 3000 ≤ 2 := cap_table
  by_cases hlim : p < 29
  · have hval := List.all_eq_true.mp check.1 p (List.mem_range'_1.mpr ⟨hp3, by omega⟩)
    rw [if_pos hp] at hval
    have hw : B p p 11 3000 ≤ J p := @of_decide_eq_true _ (Nat.decLe _ _) hval
    exact (hout p p hp3 le_rfl le_rfl 11 _ _ hl hu).trans (Nat.cast_le.mpr hw)
  have hJ : 2 ≤ (J p:ℝ) := by exact_mod_cast (Nat.le_add_right 2 _ : 2 ≤ J p)
  apply le_trans _ hJ
  by_cases h31 : p ≤ 31
  · exact (hout 29 31 (by decide) (by omega) h31 11 _ _ hl hu).trans
      (by exact_mod_cast check.2.1)
  by_cases h272 : p ≤ 272
  · exact (hout 32 272 (by decide) (by omega) h272 11 _ _ hl hu).trans
      (by exact_mod_cast check.2.2.1)
  by_cases h1000 : p ≤ 1000
  · exact (hout 273 1000 (by decide) (by omega) h1000 11 _ _ hl hu).trans
      (by exact_mod_cast check.2.2.2)
  have hbig : (1001:ℝ) ≤ p := by exact_mod_cast (show 1001 ≤ p by omega)
  have ha : 1000 * A (y/p) ≤ 1000 := (hA _ (hx y hu)).trans
    (by exact_mod_cast he' (y/p))
  have hi := hbase (y/p) ((Nat.div_le_self _ _).trans_lt hu)
  rw [h y, ← mul_div_assoc, div_le_iff₀ hpos]
  linarith

end GoldbachSingular

namespace GoldbachSingular

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma log_up {m k : ℕ} (hm : 0 < m) (h : m < 10^k) :
    Real.log m ≤ k * ((693148:ℝ)/1000000 + 1609438/1000000) := by
  have he := Real.log_le_log (Nat.cast_pos.mpr hm : 0 < (m:ℝ))
    (show (m:ℝ) ≤ 10^k by exact_mod_cast h.le)
  rw [Real.log_pow, Real.log_ten_eq] at he
  exact he.trans (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9,
    Real.log_five_lt_d9]) (Nat.cast_nonneg _))

/-- The six exceptional primes together cost at most 96 units of the
scaled budget, in addition to twice the log of the input half. -/
lemma log_excess (P : Finset ℕ) :
    (∑ p ∈ P, Real.log p * ((if p = 3 then 47 else if p = 5 then 10 else if p = 7 then 5
      else if p = 11 then 2 else if p = 13 then 1 else if p = 17 then 1 else 0 : ℕ):ℝ)) ≤ 96 := by
  let S : Finset ℕ := {3,5,7,11,13,17}
  let e := fun p : ℕ => if p = 3 then 47 else if p = 5 then 10 else if p = 7 then 5
    else if p = 11 then 2 else if p = 13 then 1 else if p = 17 then 1 else (0:ℕ)
  have hz : (∑ p ∈ P, Real.log p * (e p : ℝ)) = ∑ p ∈ P ∩ S, Real.log p * (e p : ℝ) := by
    symm
    refine sum_subset inter_subset_left ?_
    intro p hp h
    simp [hp,S] at h
    simp [e,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2]
  change (∑ p ∈ P, Real.log p * (e p:ℝ)) ≤ _
  rw [hz]
  refine (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun p _ _ => mul_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg (e p)))).trans ?_
  have hb (x : ℝ) (hx : 0 < x) (h : x ≤ 18) : Real.log x ≤ 3 := by
    have e2 : (2.7:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he := pow_le_pow_left₀ (show (0:ℝ) ≤ 2.7 by norm_num) e2.le 3
    rw [← Real.exp_nat_mul] at he
    exact (Real.log_le_iff_le_exp hx).mpr (by norm_num at he; linarith)
  have h7 : Real.log 7 ≤ 2 := by
    have he := pow_le_pow_left₀ (show (0:ℝ) ≤ 2.7 by norm_num)
      (show (2.7:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 2
    rw [← Real.exp_nat_mul] at he
    exact (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 7)).mpr (by norm_num at he; linarith)
  norm_num [S,e]
  linarith [Real.log_three_lt_d9, Real.log_five_lt_d9, hb 11 (by norm_num) (by norm_num),
    hb 13 (by norm_num) (by norm_num), hb 17 (by norm_num) (by norm_num)]

/-- A bound on all large prefixes, uniform in the choice of excluded primes. -/
lemma large_prefix {m y : ℕ} (hm : 0 < m) (hm' : 2*m < 10^24)
    (hl : 3000 ≤ y) (hu : y < 1000000000)
    (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0)
    (hA : ∀ x : ℕ, x < 333333334 →
      1000 * (∑ j ∈ Ioc 0 x, b j) ≤
        ((if x < 3 then 1000 else if x < 5 then 500 else if x < 7 then 250
        else if x < 11 then 84 else 26 : ℕ) : ℝ))
    (hF : 61/50 ≤ -(∑ j ∈ Ioc 0 y, b j * Real.log j)) :
    201/200 ≤ -(∑ j ∈ Ioc 0 y, b j * Real.log j) -
      ∑ p ∈ m.primeFactors.erase 2,
        Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)) := by
  let C := fun p t : ℕ => -(∑ j ∈ (Ioc 0 t).filter (fun j => p ∣ j), b j)
  let P := m.primeFactors.erase 2
  let e := fun p : ℕ => if p = 3 then 47 else if p = 5 then 10 else if p = 7 then 5
    else if p = 11 then 2 else if p = 13 then 1 else if p = 17 then 1 else (0:ℕ)
  have hcost : 1000 * (∑ p ∈ P, Real.log p * C p y) ≤
      (∑ p ∈ P, Real.log p)*2 + ∑ p ∈ P, Real.log p * (e p:ℝ) := by
    rw [mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hne,hmem⟩ := mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hmem
    have h3 : 3 ≤ p := by have := hpr.two_le; omega
    have hstep := cost_step p hpr h3 b hb (fun t => ∑ j ∈ Ioc 0 t, b j) (C p)
      (fun _ => rfl) (fun _ => rfl)
    have h : 1000 * C p y ≤ ((2+e p : ℕ):ℝ) :=
      cost_bound hpr h3 _ _ (by simp [C]) hstep hA hl hu
    rw [Nat.cast_add, Nat.cast_ofNat] at h
    rw [mul_left_comm, ← mul_add]
    exact mul_le_mul_of_nonneg_left h (Real.log_natCast_nonneg _)
  have hs : (∑ p ∈ P, Real.log p) ≤ 56 := by
    apply (mass hm).trans
    have h := log_up (k:=24) hm (by omega)
    norm_num at h
    linarith
  have he : (∑ p ∈ P, Real.log p * (e p:ℝ)) ≤ 96 := log_excess P
  change 201/200 ≤ _ - ∑ p ∈ P, Real.log p * C p y
  linarith only [hF,hcost,hs,he]

end GoldbachSingular

namespace GoldbachSingular
open Finset ArithmeticFunction

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/825223b6eb46a32549080dc72f5d6dd935a0f014/proofs/ElliottHalberstamConjecture.elliott_halberstam.variants.bombieri_vinogradov.R1.H1.lean (via LTS Wiki)
/- The comparison n ≤ φ(n)τ(n) and the harmonic bound follow the merged
Bombieri–Vinogradov proof, with credit to Jonas Whidden (@kimihiro64,
commit 7a1748306e026825ed6a5555516cc2f28989b2ac, Apache-2.0), @LordMike
and the contributors credited there. Here we use the Dirichlet square
of the reciprocal function to sum the estimate. -/
lemma totient_point {n : ℕ} (hn : 0 < n) :
    1/(n.totient:ℝ) ≤ (n.divisors.card:ℝ)/n := by
  have ht : n ≤ n.totient * n.divisors.card := by
    calc
      _ = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
      _ ≤ ∑ _d ∈ n.divisors, n.totient := sum_le_sum fun d hd =>
        Nat.le_of_dvd (Nat.totient_pos.mpr hn) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)) (Nat.cast_pos.mpr hn),
    one_mul, mul_comm]
  exact_mod_cast ht

lemma totient_mass {D : ℕ} (hD : 1 ≤ D) (hU : D < 1000000000) :
    (∑ d ∈ Ioc 0 D, 1/(d.totient:ℝ)) ≤ 484 := by
  let f : ArithmeticFunction ℝ := ⟨fun j => 1/(j:ℝ), by simp⟩
  have hf (i : ℕ) : f i = 1/(i:ℝ) := rfl
  have hp (i : ℕ) : 0 ≤ f i := by rw [hf]; positivity
  have hpt (n : ℕ) (hn : 0 < n) : 1/(n.totient:ℝ) ≤ (f*f) n := by
    apply (totient_point hn).trans_eq
    rw [mul_apply, Nat.sum_divisorsAntidiagonal' (fun i j => f i * f j)]
    calc
      _ = ∑ _i ∈ n.divisors, 1/(n:ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
      _ = _ := by
        apply sum_congr rfl
        intro i hi
        have he : ((n/i:ℕ):ℝ)*i = n := by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hi)
        rw [hf, hf, div_mul_div_comm, one_mul, he]
  have hsum : ∑ j ∈ Ioc 0 D, f j ≤ 22 := by
    have hset : Ioc 0 D = Icc 1 D := by ext; simp; omega
    rw [hset]
    calc
      _ = (harmonic D : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        simp only [hf, Rat.cast_inv, Rat.cast_natCast, one_div]
      _ ≤ 1 + Real.log D := harmonic_le_one_add_log D
      _ ≤ 22 := by
        have h := log_up (k:=9) hD hU
        norm_num at h
        linarith
  refine (sum_le_sum (s:=Ioc 0 D) (fun i hi => hpt i (mem_Ioc.mp hi).1)).trans ?_
  rw [sum_Ioc_mul_eq_sum_sum]
  calc
    _ ≤ ∑ i ∈ Ioc 0 D, f i * 22 := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
      refine le_trans ?_ hsum
      exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.div_le_self _ _))
        (fun j _ _ => hp j)
    _ ≤ 484 := by rw [← sum_mul]; linarith

end GoldbachSingular

namespace GoldbachSingular
open Finset ArithmeticFunction OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R3
open scoped ArithmeticFunction.Moebius

lemma bits_lt {d k e : ℕ} (hd : d ≠ 0) (hu : d < 2^e) (hk : k ≠ 0) :
    (d^k).log2 < e*k := by
  apply (Nat.log2_lt (pow_ne_zero _ hd)).mpr
  rw [pow_mul]
  exact Nat.pow_lt_pow_left hu hk

/-- The width of the integer logarithm enclosure, including the two
roundings to whole units. No power with exponent 262144 is evaluated. -/
lemma width {d : ℕ} (hd : 2 ≤ d) (hu : d < 1000000000) :
    ((6931471808*((d^262144).log2+1)/d.totient+1 : ℕ):ℝ) -
      ((6931471803*(d^262144).log2/d.totient : ℕ):ℝ) ≤
      7000000000 * (1/(d.totient:ℝ)) + 2 := by
  let v := (d^262144).log2
  have hv : v < 30*262144 := bits_lt (d:=d) (by omega) (by omega) (by decide)
  have ht : 0 < d.totient := Nat.totient_pos.mpr (by omega)
  have ht' : (0:ℝ) < d.totient := Nat.cast_pos.mpr ht
  have hgap : 6931471808*(v+1) ≤ 6931471803*v + 7000000000 := by omega
  have h1 : (6931471808*(v+1)/d.totient) * d.totient ≤ 6931471808*(v+1) :=
    Nat.div_mul_le_self _ _
  have h2 : 6931471803*v ≤ (6931471803*v/d.totient + 1) * d.totient := by
    simpa only [Nat.mul_comm] using (Nat.lt_mul_div_succ (6931471803*v) ht).le
  have h3 :
      ((6931471808*(v+1)/d.totient:ℕ):ℝ) * d.totient ≤
        (((6931471803*v/d.totient:ℕ):ℝ) + 1) * d.totient + 7000000000 := by
    exact_mod_cast h1.trans (hgap.trans (Nat.add_le_add_right h2 7000000000))
  rw [Nat.cast_add, Nat.cast_one, ← mul_div_assoc, mul_one]
  apply (mul_le_mul_iff_left₀ ht').mp
  rw [add_mul, div_mul_cancel₀ _ ht'.ne']
  change (((6931471808*(v+1)/d.totient:ℕ):ℝ)+1-((6931471803*v/d.totient:ℕ):ℝ))*d.totient ≤ _
  linarith only [h3]

lemma row_round {D : ℕ} (hD : 1 ≤ D) (hU : D < 1000000000)
    (S : Finset ℕ) (hs : S ⊆ Icc 2 D) :
    let L := ((∑ d ∈ S, 6931471803*(d^262144).log2/d.totient : ℕ):ℝ)
    let U := ((∑ d ∈ S, (6931471808*((d^262144).log2+1)/d.totient+1) : ℕ):ℝ)
    let M := (2621440000000000:ℝ) * ∑ d ∈ S, Real.log d / d.totient
    M - L ≤ 3400000000000 ∧ U - M ≤ 3400000000000 := by
  intro L U M
  have hcomp : L ≤ M ∧ M ≤ U := by
    have hl : ((6931471803:ℕ):ℝ) ≤ ((10000000000:ℕ):ℝ)*Real.log 2 := by
      norm_num
      linarith [Real.log_two_gt_d9]
    have hu : ((10000000000:ℕ):ℝ)*Real.log 2 ≤ ((6931471808:ℕ):ℝ) := by
      norm_num
      linarith [Real.log_two_lt_d9]
    have hb (d : ℕ) (hd : d ∈ S) := weight_box (k:=262144) (mem_Icc.mp (hs hd)).1 hl hu
    unfold L M U
    rw [Nat.cast_sum, Nat.cast_sum, mul_sum]
    constructor
    · exact sum_le_sum fun d hd => (hb d hd).1
    · exact sum_le_sum fun d hd => (hb d hd).2
  have hcard : (S.card:ℝ) ≤ 1000000000 := by
    have h := card_le_card hs
    rw [Nat.card_Icc] at h
    exact_mod_cast (show S.card ≤ 1000000000 by omega)
  have hr : (∑ d ∈ S, 1/(d.totient:ℝ)) ≤ 484 := by
    refine le_trans ?_ (totient_mass hD hU)
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      obtain ⟨hd,h⟩ := mem_Icc.mp (hs hd)
      exact mem_Ioc.mpr ⟨by omega,h⟩
    · intros; positivity
  have hgap : U - L ≤ 3400000000000 := by
    unfold L U
    rw [Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    calc
      _ ≤ ∑ d ∈ S, (7000000000 * (1/(d.totient:ℝ)) + 2) := by
        refine sum_le_sum fun d hd => ?_
        obtain ⟨hd,h⟩ := mem_Icc.mp (hs hd)
        exact width hd (h.trans_lt hU)
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        linarith only [hr,hcard]
  constructor <;> linarith only [hgap,hcomp.1,hcomp.2]

/-- Convert a margin of 1/200 to the exact strict integer comparison. -/
lemma integer_transfer (m D : ℕ) (hd : 1 ≤ D) (hu : D < 1000000000)
    (f : ArithmeticFunction ℝ)
    (hf : ∀ d, f d = if d.Coprime (2*m) then (μ d : ℝ)/d.totient else 0)
    (h : 201/200 ≤ -(∑ d ∈ Ioc 0 D, f d * Real.log d)) :
    let row := fun j => (Icc 2 D).filter (fun d : ℕ =>
      d.Coprime (2*m) ∧ Squarefree d ∧ cardFactors d % 2 = j)
    262144*10000000000 + ∑ d ∈ row 0, (6931471808*((d^262144).log2+1)/d.totient+1) <
      ∑ d ∈ row 1, 6931471803*(d^262144).log2/d.totient := by
  intro row
  rw [← parity_difference (2*m) D f hf] at h
  change 201/200 ≤ (∑ d ∈ row 1, Real.log d/d.totient) - ∑ d ∈ row 0, Real.log d/d.totient at h
  have hr (j : ℕ) := row_round hd hu (row j) (filter_subset _ _)
  apply (Nat.cast_lt (α:=ℝ)).mp
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
  linarith only [(hr 0).2,(hr 1).1,h]

end GoldbachSingular

namespace GoldbachSingular
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- For squarefree odd inputs the sum of logarithms over the small odd
prime support gives the entire logarithm, including the last endpoint. -/
lemma split_primes {y N : ℕ} (hy : y ≤ N) (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0) :
    -(∑ j ∈ Ioc 0 y, b j * Real.log j) =
    ∑ p ∈ (Icc 3 N).filter Nat.Prime,
      Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)) := by
  let S := (Icc 3 N).filter Nat.Prime
  have h := cost_identity S (fun _ hp => (mem_filter.mp hp).2) y b hb

  apply sub_eq_zero.mp
  rw [← h]
  apply neg_eq_zero.mpr
  refine sum_eq_zero fun j hj => ?_
  by_cases hc : j.Coprime 2
  · have hset : j.primeFactors ⊆ S := by
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hd := Nat.dvd_of_mem_primeFactors hp
      have hne : p ≠ 2 := fun he => hp'.coprime_iff_not_dvd.mp
        (hc.coprime_dvd_left hd) (by rw [he])
      have h3 : 3 ≤ p := by have := hp'.two_le; omega
      obtain ⟨hj,hu⟩ := mem_Ioc.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h3,(Nat.le_of_dvd hj hd).trans (hu.trans hy)⟩,hp'⟩
    rw [sdiff_eq_empty_iff_subset.mpr hset, sum_empty, mul_zero]
  · simp [hb,hc]

/-- A price per unit of log mass controls every possible subset of omitted
primes. The resulting finite criterion is independent of m. -/
lemma capped_lower {m y N : ℕ} (hm : 0 < m) (hy : y ≤ N)
    (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0)
    (v : ℝ) (hv : 0 ≤ v) :
    (∑ p ∈ (Icc 3 N).filter Nat.Prime,
      Real.log p * min v (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j))) - v * Real.log m ≤
      -(∑ j ∈ Ioc 0 y, b j * Real.log j) -
        ∑ p ∈ m.primeFactors.erase 2,
          Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)) := by
  let C := fun p : ℕ => -(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)
  let S := (Icc 3 N).filter Nat.Prime
  let P := m.primeFactors.erase 2
  have hzero (p : ℕ) (hp : p ∈ P) (hu : p ∉ S) : C p = 0 := by
    obtain ⟨hne,hmem⟩ := mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hmem
    have h3 : 3 ≤ p := by have := hpr.two_le; omega
    unfold C
    apply neg_eq_zero.mpr
    refine sum_eq_zero fun j hj => ?_
    obtain ⟨hj,hd⟩ := mem_filter.mp hj
    obtain ⟨hj,h⟩ := mem_Ioc.mp hj
    exact (hu (mem_filter.mpr ⟨mem_Icc.mpr
      ⟨h3,(Nat.le_of_dvd hj hd).trans (h.trans hy)⟩,hpr⟩)).elim
  have hcharge : (∑ p ∈ P, Real.log p * C p) - v * Real.log m ≤
      ∑ p ∈ S, (Real.log p * C p - Real.log p * min v (C p)) := by
    apply (sub_le_sub_left (mul_le_mul_of_nonneg_left (mass hm) hv) _).trans
    change (∑ p ∈ P, Real.log p * C p) - v * (∑ p ∈ P, Real.log p) ≤ _
    rw [mul_sum, ← sum_sub_distrib]
    refine le_trans (sum_le_sum (g:=fun (p : ℕ) => Real.log p * C p - Real.log p * min v (C p))
      (fun p _ => ?_)) ?_
    · rw [mul_comm v]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.log_natCast_nonneg p)) _
    · have hcut : (∑ p ∈ P, (Real.log p * C p - Real.log p * min v (C p))) =
          ∑ p ∈ P ∩ S, (Real.log p * C p - Real.log p * min v (C p)) := by
        symm
        apply sum_subset inter_subset_left
        intro p hp h
        have hu : p ∉ S := fun hh => h (mem_inter.mpr ⟨hp,hh⟩)
        simp [hzero p hp hu, min_eq_right hv]
      rw [hcut]
      exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p _ _ =>
        sub_nonneg.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.log_natCast_nonneg p)))
  rw [sum_sub_distrib] at hcharge
  rw [split_primes hy b hb]
  change (∑ p ∈ S, Real.log p * min v (C p)) - v * Real.log m ≤
    (∑ p ∈ S, Real.log p * C p) - ∑ p ∈ P, Real.log p * C p
  linarith only [hcharge]

end GoldbachSingular

namespace GoldbachSingular
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma cost_unit {d : ℕ} (hd : 0 < d)
    (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0) :
    (((if d % 2 == 0 then 0 else
      (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)) : ℤ) : ℝ)
      ≤ -10000000 * b d := by
  have h2 : d.Coprime 2 ↔ ¬ d % 2 = 0 := by
    rw [Nat.coprime_two_right, ← Nat.not_even_iff_odd, Nat.even_iff]
  rw [hb]
  simp only [beq_iff_eq, h2]
  by_cases hh : d % 2 = 0
  · simp [hh]
  rw [if_neg hh, if_pos hh]
  by_cases hs : Squarefree d
  · have ht : d.totient = ∏ p ∈ d.primeFactors, (p-1) := by
      rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
        Nat.div_self hd, one_mul]
    rw [← ht, ← mul_div_assoc]
    have hφ := Nat.totient_pos.mpr hd
    apply (le_div_iff₀ (Nat.cast_pos.mpr hφ : (0:ℝ) < d.totient)).mpr
    exact_mod_cast Int.ediv_mul_le (-10000000 * μ d) (Int.ofNat_ne_zero.mpr hφ.ne')
  · simp [moebius_eq_zero_of_not_squarefree hs]

lemma multiples_list (p N : ℕ) (hp : 0 < p) (w : ℕ → ℤ) :
    ((List.range' 1 (N/p)).map (fun j => w (p*j))).sum =
      ∑ j ∈ (Ioc 0 N).filter (fun j => p ∣ j), w j := by
  rw [← List.sum_toFinset _ (List.nodup_range' 1)]
  refine sum_bij (fun j _ => p*j) ?_ ?_ ?_ (by intros; rfl)
  · intro j hj
    have hh := List.mem_range'_1.mp (List.mem_toFinset.mp hj)
    have hj' : j ≤ N/p := by omega
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hp hh.1,
      by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp hj'⟩, dvd_mul_right p j⟩
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp e
  · intro j hj
    obtain ⟨hj,hd⟩ := mem_filter.mp hj
    obtain ⟨hj,hu⟩ := mem_Ioc.mp hj
    refine ⟨j/p, List.mem_toFinset.mpr (List.mem_range'_1.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hj hd) hp, ?_⟩), Nat.mul_div_cancel' hd⟩
    have h : j/p ≤ N/p := Nat.div_le_div_right hu
    omega

lemma clipped_cost {a y N p : ℕ} (ha : a ≤ y) (hy : y ≤ N) (hp : 0 < p)
    (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0) :
    let w : ℕ → ℤ := fun d =>
      if d % 2 == 0 then 0 else
      (-10000000 * μ d) / ((∏ q ∈ d.primeFactors, (q-1) : ℕ):ℤ)
    let clip : ℕ → ℤ := fun d => if d ≤ a then w d else min 0 (w d)
    (((List.range' 1 (N/p)).map (fun j => clip (p*j))).sum : ℝ) ≤
      10000000 * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)) := by
  intro w clip
  rw [multiples_list p N hp clip, Int.cast_sum, mul_neg, ← neg_mul, mul_sum]
  let S := (Ioc 0 N).filter (fun j => p ∣ j)
  have hset : (Ioc 0 y).filter (fun j => p ∣ j) = S.filter (fun j => j ≤ y) := by
    ext j
    simp only [S,mem_filter,mem_Ioc]
    omega
  rw [hset, sum_filter (s := S)]
  apply sum_le_sum
  intro j hj
  have h : (w j:ℝ) ≤ -10000000 * b j := cost_unit (mem_Ioc.mp (mem_filter.mp hj).1).1 b hb
  by_cases hjy : j ≤ y
  · rw [if_pos hjy]
    refine le_trans ?_ h
    apply Int.cast_le.mpr
    dsimp only [clip]
    split
    · exact le_rfl
    · exact min_le_right _ _
  · rw [if_neg hjy]
    dsimp only [clip]
    rw [if_neg (show ¬ j ≤ a by omega)]
    exact_mod_cast min_le_left (0:ℤ) (w j)

end GoldbachSingular

namespace GoldbachSingular
open Real

theorem bracket (F : ℕ → ℕ → ℕ)
    (h0 : ∀ x, F 0 x = 0)
    (hs : ∀ k x, F (k+1) x = (let q := x >>> (2^k); if q == 0 then F k x else 2^k + F k q))
    (k x : ℕ) (hx : 0 < x) (hu : x < 2^(2^k)) :
    2^(F k x) ≤ x ∧ x < 2^(F k x + 1) := by
  induction k generalizing x with
  | zero => simp only [h0, pow_zero, Nat.zero_add]; exact ⟨hx, hu⟩
  | succ k ih =>
    have hd : 0 < (2:ℕ)^(2^k) := by positivity
    rw [pow_succ, mul_two, pow_add] at hu
    rw [hs, Nat.shiftRight_eq_div_pow]
    simp only [beq_iff_eq]
    split_ifs with h
    · exact ih _ hx ((Nat.div_eq_zero_iff.mp h).resolve_left hd.ne')
    · have hlo := Nat.pos_of_ne_zero h
      have hh := (Nat.div_lt_iff_lt_mul hd).mpr hu
      obtain ⟨h₁,h₂⟩ := ih _ hlo hh
      rw [Nat.add_assoc, pow_add, pow_add]
      exact ⟨by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp h₁,
        by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hd).mp h₂⟩

lemma short_power {n : ℕ} (h : n < 2^16) (e : ℕ) (he : e ≠ 0) :
    n^e < 2^(16 * e) :=
  lt_of_lt_of_eq (Nat.pow_lt_pow_left h he) (pow_mul 2 16 e).symm

lemma price_bound (bits : ℕ → ℕ → ℕ)
    (h0 : ∀ x, bits 0 x = 0)
    (hs : ∀ k x, bits (k+1) x = (let q := x >>> (2^k); if q == 0 then bits k x else 2^k + bits k q))
    (l u : ℕ → ℤ) (hl : ∀ p, l p = ((6931471803 * bits 16 (p^4096) : ℕ):ℤ))
    (hu : ∀ p, u p = ((6931471808 * (bits 16 (p^4096)+1) : ℕ):ℤ))
    (n : ℕ) (hn : 0 < n) (hn' : n ≤ 3000) :
  ((l n):ℝ) ≤ 40960000000000 * log n ∧
    40960000000000 * log n ≤ ((u n):ℝ) := by
  have bound : n^4096 < 2^(2^16) := by
    rw [show (2:ℕ)^16 = 16 * 4096 by decide]
    exact short_power (by omega) 4096 (by decide)
  obtain ⟨hlo,hhi⟩ := bracket bits h0 hs 16 (n^4096)
    (by positivity) bound
  set v := bits 16 (n^4096)
  have h1 := log_le_log (by positivity : 0 < (2:ℝ)^v)
    (show (2:ℝ)^v ≤ (n:ℝ)^4096 by exact_mod_cast hlo)
  have h2 := log_le_log (by positivity : 0 < (n:ℝ)^4096)
    (show (n:ℝ)^4096 ≤ 2^(v+1) by exact_mod_cast hhi.le)
  rw [log_pow, log_pow] at h1 h2
  have h3 := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) v)
  have h4 := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) (v+1))
  rw [hl n, hu n]
  rw [← show bits 16 (n^4096) = v from rfl] at h1 h2 h3 h4
  push_cast at h1 h2 h3 h4 ⊢
  constructor <;> linarith only [h1,h2,h3,h4]

end GoldbachSingular

namespace GoldbachSingular
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma price_single {p : ℕ} {v c l u : ℤ} {z : ℝ}
    (hc : (c:ℝ) ≤ 10000000*z) (hl : (l:ℝ) ≤ 40960000000000 * Real.log p)
    (hu : 40960000000000 * Real.log p ≤ (u:ℝ)) :
    (((min v c) * (if min v c < 0 then u else l):ℤ):ℝ) ≤
      (40960000000000 * 10000000) * (Real.log p * min ((v:ℝ)/10000000) z) := by
  have hm : ((min v c : ℤ):ℝ) ≤ 10000000 * min ((v:ℝ)/10000000) z := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 10000000)]
    rw [mul_div_cancel₀ _ (by norm_num : (10000000:ℝ) ≠ 0)]
    exact le_min (Int.cast_le.mpr (min_le_left _ _)) ((Int.cast_le.mpr (min_le_right _ _)).trans hc)
  rw [Int.cast_mul]
  calc
    _ ≤ ((min v c : ℤ):ℝ) * (40960000000000 * Real.log p) := by
      split
      · next h => exact mul_le_mul_of_nonpos_left hu (by exact_mod_cast h.le)
      · next h => exact mul_le_mul_of_nonneg_left hl (by exact_mod_cast le_of_not_gt h)
    _ ≤ (10000000 * min ((v:ℝ)/10000000) z) * (40960000000000 * Real.log p) :=
      mul_le_mul_of_nonneg_right hm (mul_nonneg (by norm_num) (Real.log_natCast_nonneg p))
    _ = _ := by ring

lemma price_total {N : ℕ} (hN : 3 ≤ N) (v : ℤ) (f : ℕ → ℤ) (C : ℕ → ℝ)
    (h : ∀ p, 3 ≤ p → p ≤ N → (f p:ℝ) ≤ (40960000000000 * 10000000) *
      (Real.log p * min ((v:ℝ)/10000000) (C p))) :
    (((List.range' 3 (N-2)).map (fun p => if p.minFac == p then f p else 0)).sum:ℝ) ≤
    (40960000000000 * 10000000) * ∑ p ∈ (Icc 3 N).filter Nat.Prime,
      Real.log p * min ((v:ℝ)/10000000) (C p) := by
  have hs : (List.range' 3 (N-2)).toFinset = Icc 3 N := by
    ext p
    rw [List.mem_toFinset,List.mem_range'_1, mem_Icc]
    omega
  rw [← List.sum_toFinset _ (List.nodup_range' 1), hs, Int.cast_sum, mul_sum, sum_filter]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hl,hu⟩ := mem_Icc.mp hp
  have he : (p.minFac == p) = true ↔ p.Prime := by
    rw [beq_iff_eq, Nat.prime_def_minFac, and_iff_right (by omega : 2 ≤ p)]
  by_cases ht : p.Prime
  · simpa only [if_pos (he.mpr ht), if_pos ht] using h p hl hu
  · simp only [if_neg (mt he.mp ht),if_neg ht,Int.cast_zero,le_refl]

lemma finish_price (m N : ℕ) (v l u s : ℤ) (B : ℝ)
    (hv : 0 ≤ v)
    (hl : (l:ℝ) ≤ 40960000000000 * Real.log 2)
    (hu : 40960000000000 * Real.log ((N+1:ℕ):ℝ) ≤ (u:ℝ))
    (hm : 3 * Real.log m ≤ 8 * Real.log ((N+1:ℕ):ℝ) - 3 * Real.log 2)
    (hs : (s:ℝ) ≤ (40960000000000 * 10000000) * B)
    (h : v * (8*u-3*l)+3*40960000000000*10050000 ≤ 3*s) :
    201/200 ≤ B - ((v:ℝ)/10000000) * Real.log m := by
  have he : (v:ℝ) * (8*u-3*l)+3*40960000000000*10050000 ≤ 3*s := by exact_mod_cast h
  have hm' : 3*(40960000000000 * Real.log m) ≤ 8*u-3*(l:ℝ) := by
    linarith only [hm,hl,hu]
  have hv' : (0:ℝ) ≤ v := by exact_mod_cast hv
  linarith only [he,hs,mul_le_mul_of_nonneg_left hm' hv']

end GoldbachSingular

namespace GoldbachSingular
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma mass_condition {m N : ℕ} (hm : 0 < m) (h : (2*m)^3 < (N+1)^8) :
    3 * Real.log m ≤ 8 * Real.log ((N+1:ℕ):ℝ) - 3 * Real.log 2 := by
  have h0 : 0 < 2*(m:ℝ) := by positivity
  have hh := Real.log_le_log (pow_pos h0 3)
    (show (2*(m:ℝ))^3 ≤ ((N+1:ℕ):ℝ)^8 by exact_mod_cast h.le)
  rw [Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hh
  norm_num at hh ⊢
  linarith

lemma short_positive (a N : ℕ) (h3 : 3 ≤ N)
    (check :
      let w : ℕ → ℤ := fun d =>
        if d % 2 == 0 then 0 else
        (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
      let clip : ℕ → ℕ → ℤ := fun a d =>
        let n := w d
        if d ≤ a then n else min 0 n
      let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
        ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
      ((List.range' 3 (N-2)).all
        (fun p => if p.minFac == p then decide (0 ≤ c a N p) else true)) = true)
    {m y : ℕ} (hm : 0 < m) (ha : a ≤ y) (hy : y ≤ N)
    (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0) :
    0 ≤ -(∑ j ∈ Ioc 0 y, b j * Real.log j) -
      ∑ p ∈ m.primeFactors.erase 2,
        Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)) := by
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  apply le_trans _ (capped_lower hm hy b hb 0 le_rfl)
  rw [zero_mul,sub_zero]
  apply sum_nonneg
  intro p hp
  obtain ⟨hi,hp⟩ := mem_filter.mp hp
  obtain ⟨hp3,hpn⟩ := mem_Icc.mp hi
  have hchk : ((List.range' 3 (N-2)).all
      (fun p => if p.minFac == p then decide (0 ≤ c a N p) else true)) = true := check
  have hval := List.all_eq_true.mp hchk p (List.mem_range'_1.mpr ⟨hp3, by omega⟩)
  rw [if_pos (beq_iff_eq.mpr hp.minFac_eq)] at hval
  have hh : 0 ≤ (c a N p : ℝ) := by exact_mod_cast (of_decide_eq_true hval : 0 ≤ c a N p)
  have hcost : (c a N p:ℝ) ≤
      10000000 * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)) :=
    clipped_cost ha hy hp.pos b hb
  exact mul_nonneg (Real.log_natCast_nonneg p) (le_min le_rfl (by linarith only [hh,hcost]))

set_option maxHeartbeats 1500000 in
lemma short_interval (a N : ℕ) (v : ℤ) (h3 : 3 ≤ N) (hU : N < 3000)
    (hv : 0 ≤ v) (hv' : 143 ≤ N → v ≤ 170000)
    (check :
      let w : ℕ → ℤ := fun d =>
        if d % 2 == 0 then 0 else
        (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
      let clip : ℕ → ℕ → ℤ := fun a d =>
        let n := w d
        if d ≤ a then n else min 0 n
      let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
        ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
      let bits : ℕ → ℕ → ℕ :=
        Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
          (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
      let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
      let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
      let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
        if p.minFac == p then
          let v := min w (c a b p)
          v * (if v < 0 then u p else l p)
        else 0
      (v:ℤ) * (8*u (N+1)-3*l 2)+3*40960000000000*10050000 ≤
        3 * ((List.range' 3 (N-2)).map (score a N v)).sum)
    {m y : ℕ} (hm : 0 < m) (hm' : 2*m < 10^24) (ha : a ≤ y) (hy : y ≤ N)
    (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0) :
    let net := -(∑ j ∈ Ioc 0 y, b j * Real.log j) -
      ∑ p ∈ m.primeFactors.erase 2,
        Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j))
    ((2*m)^3 < (y+1)^8 → 201/200 ≤ net) ∧ (143 ≤ y → 0 ≤ net) := by
  intro net
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  let C := fun p : ℕ => -(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)
  let B := ∑ p ∈ (Icc 3 N).filter Nat.Prime, Real.log p * min ((v:ℝ)/10000000) (C p)
  let s := ((List.range' 3 (N-2)).map (score a N v)).sum
  have log_bounds := price_bound bits (fun _ => rfl) (fun _ _ => rfl) l u
    (fun _ => rfl) (fun _ => rfl)
  have hs : (s:ℝ) ≤ (40960000000000 * 10000000) * B := by
    let f := fun p => let z := min v (c a N p)
                      z * (if z < 0 then u p else l p)
    apply price_total h3 v f C
    intro p hp hpn
    have pc : (c a N p:ℝ) ≤ 10000000 * C p :=
      clipped_cost ha hy (by omega : 0 < p) b hb
    have lp : (l p : ℝ) ≤ 40960000000000 * Real.log p ∧
        40960000000000 * Real.log p ≤ (u p : ℝ) := log_bounds p (by omega) (by omega)
    exact price_single pc lp.1 lp.2
  have hl : (l 2:ℝ) ≤ 40960000000000 * Real.log 2 :=
    by simpa only [Nat.cast_ofNat] using (show (l 2:ℝ) ≤ 40960000000000 * Real.log ((2:ℕ):ℝ) from
      (log_bounds 2 (by decide) (by decide)).1)
  have hu : 40960000000000 * Real.log ((N+1:ℕ):ℝ) ≤ (u (N+1):ℝ) :=
    (log_bounds (N+1) (by omega) (by omega)).2
  have hcalc : v * (8*u (N+1)-3*l 2)+3*40960000000000*10050000 ≤ 3*s := check
  have hv0 : 0 ≤ (v:ℝ) := by exact_mod_cast hv
  have base : B - ((v:ℝ)/10000000) * Real.log m ≤ net :=
    capped_lower hm hy b hb _ (by positivity)
  constructor
  · intro hw
    have hh := hw.trans_le (Nat.pow_le_pow_left (by omega : y+1 ≤ N+1) 8)
    exact (finish_price m N v _ _ _ B hv hl hu (mass_condition hm hh) hs hcalc).trans base
  · intro hy'
    have h1 : (2*1:ℕ)^3 < (N+1)^8 := lt_of_lt_of_le (by decide : (2*1:ℕ)^3 < 4^8)
      (Nat.pow_le_pow_left (by omega) _)
    have hB := finish_price 1 N v _ _ _ B hv hl hu (mass_condition (by decide) h1) hs hcalc
    rw [Nat.cast_one,Real.log_one,mul_zero,sub_zero] at hB
    have hvm : (v:ℝ) ≤ 170000 := by exact_mod_cast hv' (by omega)
    have hlm : Real.log m ≤ 56 := by
      have h := log_up (k:=24) hm (by omega)
      norm_num at h
      linarith only [h]
    have hx := mul_le_mul hvm hlm (Real.log_natCast_nonneg m) (by norm_num)
    exact le_trans (by linarith only [hx,hB]) base

end GoldbachSingular

namespace GoldbachSingular
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma positive_1 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  ((List.range' 3 (14-2)).all
    (fun p => if p.minFac == p then decide (0 ≤ c 1 14 p) else true)) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma positive_15 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  ((List.range' 3 (50-2)).all
    (fun p => if p.minFac == p then decide (0 ≤ c 15 50 p) else true)) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma positive_51 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  ((List.range' 3 (114-2)).all
    (fun p => if p.minFac == p then decide (0 ≤ c 51 114 p) else true)) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma positive_115 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  ((List.range' 3 (142-2)).all
    (fun p => if p.minFac == p then decide (0 ≤ c 115 142 p) else true)) = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_68 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (333333:ℤ) * (8*u (76+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (76-2)).map (score 68 76 333333)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_77 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (277777:ℤ) * (8*u (86+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (86-2)).map (score 77 86 277777)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_87 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (238095:ℤ) * (8*u (94+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (94-2)).map (score 87 94 238095)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_95 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (238095:ℤ) * (8*u (97+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (97-2)).map (score 95 97 238095)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_98 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (217391:ℤ) * (8*u (114+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (114-2)).map (score 98 114 217391)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_115 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (170000:ℤ) * (8*u (144+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (144-2)).map (score 115 144 170000)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_145 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (142857:ℤ) * (8*u (182+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (182-2)).map (score 145 182 142857)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_183 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (121951:ℤ) * (8*u (218+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (218-2)).map (score 183 218 121951)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_219 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (100000:ℤ) * (8*u (258+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (258-2)).map (score 219 258 100000)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_259 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (89285:ℤ) * (8*u (318+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (318-2)).map (score 259 318 89285)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_319 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (66666:ℤ) * (8*u (394+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (394-2)).map (score 319 394 66666)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_395 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (56179:ℤ) * (8*u (480+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (480-2)).map (score 395 480 56179)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_481 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (45045:ℤ) * (8*u (580+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (580-2)).map (score 481 580 45045)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_581 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (40000:ℤ) * (8*u (688+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (688-2)).map (score 581 688 40000)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_689 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (34246:ℤ) * (8*u (830+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (830-2)).map (score 689 830 34246)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_831 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (28409:ℤ) * (8*u (994+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (994-2)).map (score 831 994 28409)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_995 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (24509:ℤ) * (8*u (1166+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (1166-2)).map (score 995 1166 24509)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_1167 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (21459:ℤ) * (8*u (1364+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (1364-2)).map (score 1167 1364 21459)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_1365 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (17793:ℤ) * (8*u (1622+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (1622-2)).map (score 1365 1622 17793)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_1623 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (15151:ℤ) * (8*u (1936+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (1936-2)).map (score 1623 1936 15151)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_1937 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (13157:ℤ) * (8*u (2244+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (2244-2)).map (score 1937 2244 13157)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_2245 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (11337:ℤ) * (8*u (2602+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (2602-2)).map (score 2245 2602 11337)).sum := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
lemma test_2603 :
  let w : ℕ → ℤ := fun d =>
    if d % 2 == 0 then 0 else
    (-10000000 * μ d) / ((∏ p ∈ d.primeFactors, (p-1) : ℕ):ℤ)
  let clip : ℕ → ℕ → ℤ := fun a d =>
    let n := w d
    if d ≤ a then n else min 0 n
  let c : ℕ → ℕ → ℕ → ℤ := fun a b p =>
    ((List.range' 1 (b/p)).map (fun j => clip a (p*j))).sum
  let bits : ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun k f x => let q := x >>> (2^k); if q == 0 then f x else 2^k + f q)
  let l : ℕ → ℤ := fun p => (6931471803 * bits 16 (p^4096) : ℕ)
  let u : ℕ → ℤ := fun p => (6931471808 * (bits 16 (p^4096)+1) : ℕ)
  let score : ℕ → ℕ → ℤ → ℕ → ℤ := fun a b w p =>
    if p.minFac == p then
      let v := min w (c a b p)
      v * (if v < 0 then u p else l p)
    else 0
  (9823:ℤ) * (8*u (2999+1)-3*l 2)+3*40960000000000*10050000 ≤
    3 * ((List.range' 3 (2999-2)).map (score 2603 2999 9823)).sum := by
  decide +kernel

end GoldbachSingular

namespace GoldbachSingular
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma initial_nonneg {m y : ℕ} (hm : 0 < m) (hl : 1 ≤ y) (hu : y ≤ 142)
    (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0) :
    0 ≤ -(∑ j ∈ Ioc 0 y, b j * Real.log j) -
      ∑ p ∈ m.primeFactors.erase 2,
        Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j)) := by
  by_cases cut : y < 51
  · by_cases cut : y < 15
    · exact short_positive 1 14 (by decide) positive_1 hm (by omega) (by omega) b hb
    · exact short_positive 15 50 (by decide) positive_15 hm (by omega) (by omega) b hb
  · by_cases cut : y < 115
    · exact short_positive 51 114 (by decide) positive_51 hm (by omega) (by omega) b hb
    · exact short_positive 115 142 (by decide) positive_115 hm (by omega) (by omega) b hb

set_option maxHeartbeats 2400000 in
lemma short_rows {m y : ℕ} (hm : 0 < m) (hm' : 2*m < 10^24) (hl : 68 ≤ y) (hu : y < 3000)
    (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0) :
    let net := -(∑ j ∈ Ioc 0 y, b j * Real.log j) -
      ∑ p ∈ m.primeFactors.erase 2,
        Real.log p * (-(∑ j ∈ (Ioc 0 y).filter (fun j => p ∣ j), b j))
    ((2*m)^3 < (y+1)^8 → 201/200 ≤ net) ∧ (143 ≤ y → 0 ≤ net) := by
  by_cases cut : y < 395
  · by_cases cut : y < 115
    · by_cases cut : y < 87
      · by_cases cut : y < 77
        · exact short_interval 68 76 333333 (by decide) (by decide) (by decide)
            (by decide) test_68 hm hm' (by omega) (by omega) b hb
        · exact short_interval 77 86 277777 (by decide) (by decide) (by decide)
            (by decide) test_77 hm hm' (by omega) (by omega) b hb
      · by_cases cut : y < 95
        · exact short_interval 87 94 238095 (by decide) (by decide) (by decide)
            (by decide) test_87 hm hm' (by omega) (by omega) b hb
        · by_cases cut : y < 98
          · exact short_interval 95 97 238095 (by decide) (by decide) (by decide)
              (by decide) test_95 hm hm' (by omega) (by omega) b hb
          · exact short_interval 98 114 217391 (by decide) (by decide) (by decide)
              (by decide) test_98 hm hm' (by omega) (by omega) b hb
    · by_cases cut : y < 219
      · by_cases cut : y < 145
        · exact short_interval 115 144 170000 (by decide) (by decide) (by decide)
            (by decide) test_115 hm hm' (by omega) (by omega) b hb
        · by_cases cut : y < 183
          · exact short_interval 145 182 142857 (by decide) (by decide) (by decide)
              (by decide) test_145 hm hm' (by omega) (by omega) b hb
          · exact short_interval 183 218 121951 (by decide) (by decide) (by decide)
              (by decide) test_183 hm hm' (by omega) (by omega) b hb
      · by_cases cut : y < 259
        · exact short_interval 219 258 100000 (by decide) (by decide) (by decide)
            (by decide) test_219 hm hm' (by omega) (by omega) b hb
        · by_cases cut : y < 319
          · exact short_interval 259 318 89285 (by decide) (by decide) (by decide)
              (by decide) test_259 hm hm' (by omega) (by omega) b hb
          · exact short_interval 319 394 66666 (by decide) (by decide) (by decide)
              (by decide) test_319 hm hm' (by omega) (by omega) b hb
  · by_cases cut : y < 1167
    · by_cases cut : y < 689
      · by_cases cut : y < 481
        · exact short_interval 395 480 56179 (by decide) (by decide) (by decide)
            (by decide) test_395 hm hm' (by omega) (by omega) b hb
        · by_cases cut : y < 581
          · exact short_interval 481 580 45045 (by decide) (by decide) (by decide)
              (by decide) test_481 hm hm' (by omega) (by omega) b hb
          · exact short_interval 581 688 40000 (by decide) (by decide) (by decide)
              (by decide) test_581 hm hm' (by omega) (by omega) b hb
      · by_cases cut : y < 831
        · exact short_interval 689 830 34246 (by decide) (by decide) (by decide)
            (by decide) test_689 hm hm' (by omega) (by omega) b hb
        · by_cases cut : y < 995
          · exact short_interval 831 994 28409 (by decide) (by decide) (by decide)
              (by decide) test_831 hm hm' (by omega) (by omega) b hb
          · exact short_interval 995 1166 24509 (by decide) (by decide) (by decide)
              (by decide) test_995 hm hm' (by omega) (by omega) b hb
    · by_cases cut : y < 1937
      · by_cases cut : y < 1365
        · exact short_interval 1167 1364 21459 (by decide) (by decide) (by decide)
            (by decide) test_1167 hm hm' (by omega) (by omega) b hb
        · by_cases cut : y < 1623
          · exact short_interval 1365 1622 17793 (by decide) (by decide) (by decide)
              (by decide) test_1365 hm hm' (by omega) (by omega) b hb
          · exact short_interval 1623 1936 15151 (by decide) (by decide) (by decide)
              (by decide) test_1623 hm hm' (by omega) (by omega) b hb
      · by_cases cut : y < 2245
        · exact short_interval 1937 2244 13157 (by decide) (by decide) (by decide)
            (by decide) test_1937 hm hm' (by omega) (by omega) b hb
        · by_cases cut : y < 2603
          · exact short_interval 2245 2602 11337 (by decide) (by decide) (by decide)
              (by decide) test_2245 hm hm' (by omega) (by omega) b hb
          · exact short_interval 2603 2999 9823 (by decide) (by decide) (by decide)
              (by decide) test_2603 hm hm' (by omega) (by omega) b hb

end GoldbachSingular

namespace GoldbachSingular
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma little_prefix (b : ArithmeticFunction ℝ)
    (hb : ∀ j, b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0)
    (x : ℕ) (hx : x < 11) :
    1000 * (∑ j ∈ Ioc 0 x, b j) ≤
        ((if x < 3 then 1000 else if x < 5 then 500 else if x < 7 then 250
        else if x < 11 then 84 else 26 : ℕ) : ℝ) := by
  have h : ∀ t : Fin 11, 1000 * (∑ j ∈ Ioc 0 t.val,
      if j.Coprime 2 then (μ j : ℚ)/j.totient else 0) ≤
        ((if t.val < 3 then 1000 else if t.val < 5 then 500 else if t.val < 7 then 250
        else if t.val < 11 then 84 else 26 : ℕ) : ℚ) := by decide +kernel
  have hc := (Rat.cast_le (K:=ℝ)).mpr (h ⟨x,hx⟩)
  simp only [Rat.cast_mul, Rat.cast_sum, apply_ite (fun q : ℚ => (q:ℝ)), Rat.cast_div, Rat.cast_intCast,
    Rat.cast_natCast, Rat.cast_zero, Rat.cast_ofNat] at hc
  simpa only [hb] using hc

end GoldbachSingular

open GoldbachSingular Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- One-sided ordinary sum over odd positive integers. -/
def H1 : Prop := ∀ x : ℕ, 11 ≤ x → x < 333333334 →
  (∑ j ∈ (Finset.Ioc 0 x).filter (fun j => j.Coprime 2),
    (ArithmeticFunction.moebius j : ℝ) / j.totient) ≤ 13/500

/-- Lower bound on the corresponding logarithmically weighted prefix. -/
def H2 : Prop := ∀ y : ℕ, 3000 ≤ y → y < 1000000000 →
  61/50 ≤ -(∑ j ∈ (Finset.Ioc 0 y).filter (fun j => j.Coprime 2),
    (ArithmeticFunction.moebius j : ℝ) / j.totient * Real.log j)

lemma cutoff_bound {m : ℕ} (hm : 40000 < m) :
    68 ≤ Nat.sqrt (2*m / Nat.sqrt (Nat.sqrt (2*m))) := by
  have hp := OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R3.size_relation
    m (by omega)
  by_contra h
  have h1 := Nat.pow_le_pow_left (by omega : 80002 ≤ 2*m) 3
  have h2 := Nat.pow_le_pow_left
    (by omega : Nat.sqrt (2*m / Nat.sqrt (Nat.sqrt (2*m))) + 1 ≤ 68) 8
  omega

lemma cutoff_small {m : ℕ} (hm : 0 < m) (hu : 2*m < 1863000000) :
    Nat.sqrt (2*m / Nat.sqrt (Nat.sqrt (2*m))) < 3000 := by
  let k := Nat.sqrt (Nat.sqrt (2*m))
  have hk : 0 < k := by
    change 1 ≤ Nat.sqrt (Nat.sqrt (2*m))
    apply Nat.le_sqrt.mpr
    apply Nat.le_sqrt.mpr
    omega
  apply Nat.sqrt_lt.mpr
  apply (Nat.div_lt_iff_lt_mul hk).mpr
  change 2*m < 9000000*k
  by_cases h : 207 ≤ k
  · omega
  · have h4 : 2*m < (k+1)^4 := by
      have hq := Nat.lt_succ_sqrt' (Nat.sqrt (2*m))
      have hq' : Nat.sqrt (2*m)+1 ≤ (k+1)^2 := hq
      exact lt_of_lt_of_le (Nat.lt_succ_sqrt' (2*m))
        (by simpa only [← pow_mul] using Nat.pow_le_pow_left hq' 2)
    have h3 := Nat.pow_le_pow_left (by omega : k+1 ≤ 207) 3
    have h2 := Nat.pow_le_pow_left (by omega : k+1 ≤ 207) 2
    have a := Nat.mul_le_mul_left k h3
    have b := Nat.mul_le_mul h2 (by omega : k+1 ≤ 2*k)
    nlinarith only [a,b,h4,hk]

set_option maxHeartbeats 1200000 in
lemma at_cutoff (m : ℕ) (hm : 40000 < m) (hm' : 2*m < 10^24)
    (D : ℕ) (hD : 68 ≤ D) (hU : D < 1000000000) (hsize : (2*m)^3 < (D+1)^8)
    (hbig : 3000 ≤ D → H1 ∧ H2) :
    let row := fun j => (Icc 2 D).filter (fun d : ℕ =>
      d.Coprime (2*m) ∧ Squarefree d ∧ cardFactors d % 2 = j)
    262144*10000000000 + ∑ d ∈ row 0, (6931471808*((d^262144).log2+1)/d.totient+1) <
      ∑ d ∈ row 1, 6931471803*(d^262144).log2/d.totient := by
  have hm0 : 0 < m := by omega
  let b : ArithmeticFunction ℝ := ⟨fun j => if j.Coprime 2 then (μ j : ℝ)/j.totient else 0, by simp⟩
  let f : ArithmeticFunction ℝ := ⟨fun j => if j.Coprime (2*m) then (μ j : ℝ)/j.totient else 0,
    by simp⟩
  have hb (j : ℕ) : b j = if j.Coprime 2 then (μ j : ℝ)/j.totient else 0 := rfl
  have hf (j : ℕ) : f j = if j.Coprime (2*m) then (μ j : ℝ)/j.totient else 0 := rfl
  obtain ⟨c,hc,hc0,hid⟩ :=
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R3.remove_factors 2 (2*m)
      (dvd_mul_right _ _) b f hb hf
  apply integer_transfer m D (by omega) hU f hf
  refine transfer m D hm0 (by omega) b f c hb hf hc hc0 hid _ ?_
  intro y hy hdy
  by_cases hlarge : 3000 ≤ y
  · obtain ⟨hA,hF⟩ := hbig (hlarge.trans hdy)
    refine le_trans (b:=201/200) (by split <;> norm_num) ?_
    apply large_prefix hm0 hm' hlarge (hdy.trans_lt hU) b hb
    · intro x hx
      by_cases h11 : x < 11
      · exact little_prefix b hb x h11
      have hp := hA x (by omega) hx
      rw [sum_filter] at hp
      change (∑ j ∈ Ioc 0 x, b j) ≤ 13/500 at hp
      rw [if_neg (by omega : ¬ x < 3), if_neg (by omega : ¬ x < 5),
        if_neg (by omega : ¬ x < 7), if_neg h11]
      norm_num
      linarith only [hp]
    · have hp := hF y hlarge (hdy.trans_lt hU)
      simpa only [hb,sum_filter,ite_mul,zero_mul] using hp
  · by_cases h : y = D
    · subst y
      rw [if_pos rfl]
      exact (short_rows hm0 hm' hD (by omega) b hb).1 hsize
    · rw [if_neg h]
      by_cases h142 : y ≤ 142
      · exact initial_nonneg hm0 hy h142 b hb
      · exact (short_rows hm0 hm' (by omega) (by omega) b hb).2 (by omega)

/-- Unconditional verification up to the first input whose cutoff reaches
3000. The argument also applies when the cutoff later drops below 3000. -/
theorem finite_rows (m : ℕ) (hm : 40000 < m) (hu : 2*m < 1863000000) :
    let D := Nat.sqrt ((2*m) / Nat.sqrt (Nat.sqrt (2*m)))
    let row := fun j => (Icc 2 D).filter (fun d : ℕ =>
      d.Coprime (2*m) ∧ Squarefree d ∧ cardFactors d % 2 = j)
    262144*10000000000 + ∑ d ∈ row 0, (6931471808*((d^262144).log2+1)/d.totient+1) <
      ∑ d ∈ row 1, 6931471803*(d^262144).log2/d.totient := by
  have hc := cutoff_small (by omega : 0 < m) hu
  exact at_cutoff m hm (by omega) _ (cutoff_bound hm) (by omega)
    (OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R3.size_relation m (by omega))
    (by intro h; omega)

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R3.H3 := by
  intro h1 h2 m hm hu
  dsimp only
  intro _ hd
  exact at_cutoff m hm hu _ (cutoff_bound hm) hd
    (OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R3.size_relation m (by omega))
    (fun _ => ⟨h1,h2⟩)

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R3_H3_R1

import OMAReductions.R_oeis_a192718_R1
import Mathlib

/-!
Proof of `oeis-a192718.R1.H1`: Cooper–Riasanovsky 15-mod-16 vanishing for `g = 1 / Sigma`
in `PowerSeries (ZMod 2)`: `∀ m ≥ 1, coeff (16 * m + 15) g = 0` (in fact for all `m : ℕ`).

Outline:
1. For odd `u`, `Odd (σ(u)) ↔ IsSquare u`, so the odd part of `Sigma` over `ZMod 2` is
   `∑ j, X ^ ((2*j + 1)^2) = X * ψ(X^8)`, where `ψ(X) = ∑ j, X ^ (j*(j+1)/2)`.
2. Using Frobenius `f^2 = f(X^2)` in `PowerSeries (ZMod 2)`, `Sigma * g = 1` gives
   `Sigma(X^2) * g = Sigma`, so extracting the odd part gives `oddHalf g = ψ(X^4) * g`.
   Iterating four times yields `oddHalf^[4] g = (ψ * ψ(X^2)) * oddHalf (ψ * g)`, which
   reduces `coeff (16 * m + 15) g = 0` to `oddHalf (Sigma * ψ) = 0`.
3. Taking the formal logarithmic derivative `θ(f) = ∑ n * f_n X^n` of Euler's pentagonal
   product `E = PowerSeries.pentagonalSeries ℤ` yields `θ(E) = -E * (Sigma_ℤ - 1)`. Reducing
   modulo `2` gives `θ(E₂^3) = E₂^3 * (Sigma + 1)`, hence `oddHalf (Sigma * E₂^3) = 0`.
4. A purely algebraic finite-Laurent-polynomial proof of Jacobi's triple product in
   `AddMonoidAlgebra ℤ (ℤ × ℤ)` (evaluating at `z = i`, `z = -1`, `z = q`) establishes
   `ψ = E₂^3` in `PowerSeries (ZMod 2)`, completing the proof.
-/

open Finset PowerSeries
open scoped Classical

namespace ProofA192718R1H1

private noncomputable abbrev Sig : PowerSeries (ZMod 2) := OMA.S_oeis_a192718.Sigma

/-! ### Part 1: Basic `ZMod 2` and `PowerSeries` helpers (`substPow`, `oddHalf`, Frobenius) -/

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl
private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by fin_cases a <;> rfl
private lemma zmod2_neg_eq (a : ZMod 2) : -a = a := by fin_cases a <;> rfl

private noncomputable def substPow {R : Type*} [CommSemiring R] (k : ℕ) (f : PowerSeries R) :
    PowerSeries R :=
  PowerSeries.mk fun n => if k ∣ n then PowerSeries.coeff (n / k) f else 0

private lemma coeff_substPow {R : Type*} [CommSemiring R] (k : ℕ) (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (substPow k f) = if k ∣ n then PowerSeries.coeff (n / k) f else 0 :=
  PowerSeries.coeff_mk n _

private lemma substPow_one {R : Type*} [CommSemiring R] (k : ℕ) (hk : 1 ≤ k) :
    substPow k (1 : PowerSeries R) = 1 := by
  ext n
  rw [coeff_substPow]
  by_cases hn : n = 0
  · subst hn; simp [PowerSeries.coeff_one]
  · conv_rhs => rw [PowerSeries.coeff_one, if_neg hn]
    split_ifs with hd
    · rw [PowerSeries.coeff_one, if_neg]
      obtain ⟨m, rfl⟩ := hd
      have : m ≠ 0 := by rintro rfl; simp at hn
      rw [Nat.mul_div_cancel_left m (by omega)]
      exact this
    · rfl

private lemma substPow_add {R : Type*} [CommSemiring R] (k : ℕ) (f g : PowerSeries R) :
    substPow k (f + g) = substPow k f + substPow k g := by
  ext n
  simp only [map_add, coeff_substPow]
  split_ifs <;> simp

private lemma substPow_sub {R : Type*} [CommRing R] (k : ℕ) (f g : PowerSeries R) :
    substPow k (f - g) = substPow k f - substPow k g := by
  ext n
  simp only [map_sub, coeff_substPow]
  split_ifs <;> simp

private lemma substPow_X_pow {R : Type*} [CommSemiring R] (k m : ℕ) (hk : 1 ≤ k) :
    substPow k ((X : PowerSeries R) ^ m) = X ^ (k * m) := by
  ext n
  rw [coeff_substPow]
  by_cases hd : k ∣ n
  · rw [if_pos hd, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    obtain ⟨q, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left q (by omega)]
    by_cases hqm : q = m
    · subst hqm; simp
    · rw [if_neg hqm, if_neg (fun h => hqm (Nat.eq_of_mul_eq_mul_left (by omega) h))]
  · rw [if_neg hd, PowerSeries.coeff_X_pow, if_neg]
    intro h; exact hd ⟨m, h⟩

private lemma substPow_mul {R : Type*} [CommSemiring R] (k : ℕ) (hk : 1 ≤ k)
    (f g : PowerSeries R) :
    substPow k (f * g) = substPow k f * substPow k g := by
  ext n
  rw [coeff_substPow, PowerSeries.coeff_mul]
  by_cases hd : k ∣ n
  · rw [if_pos hd, PowerSeries.coeff_mul]
    obtain ⟨m, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left m (by omega)]
    symm
    rw [← Finset.sum_filter_of_ne (p := fun x : ℕ × ℕ => k ∣ x.1 ∧ k ∣ x.2)]
    · symm
      refine Finset.sum_bij (fun x _ => (k * x.1, k * x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        have hsum : x.1 + x.2 = m := by simpa using hx
        have hkm : k * x.1 + k * x.2 = k * m := by rw [← mul_add, hsum]
        exact Finset.mem_filter.mpr ⟨by simpa using hkm,
          dvd_mul_right k x.1, dvd_mul_right k x.2⟩
      · intro x₁ _ x₂ _ h
        have h1 : k * x₁.1 = k * x₂.1 := congr_arg Prod.fst h
        have h2 : k * x₁.2 = k * x₂.2 := congr_arg Prod.snd h
        exact Prod.ext (Nat.eq_of_mul_eq_mul_left (by omega) h1)
          (Nat.eq_of_mul_eq_mul_left (by omega) h2)
      · intro y hy
        rw [Finset.mem_filter] at hy
        have hsum : y.1 + y.2 = k * m := by simpa using hy.1
        obtain ⟨a, ha⟩ := hy.2.1
        obtain ⟨b, hb⟩ := hy.2.2
        have hab : k * (a + b) = k * m := by linarith
        have hab' : a + b = m := Nat.eq_of_mul_eq_mul_left (by omega) hab
        exact ⟨(a, b), by simpa using hab', Prod.ext ha.symm hb.symm⟩
      · intro x _
        have hk0 : 0 < k := by omega
        simp only [coeff_substPow, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ hk0]
    · intro x _ hne
      simp only [coeff_substPow] at hne
      constructor
      · by_contra h1; rw [if_neg h1, zero_mul] at hne; exact hne rfl
      · by_contra h2; rw [if_neg h2, mul_zero] at hne; exact hne rfl
  · rw [if_neg hd, PowerSeries.coeff_mul]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = n := by simpa using hx
    rw [coeff_substPow, coeff_substPow]
    by_cases h1 : k ∣ x.1
    · have h2 : ¬ k ∣ x.2 := fun h2 => hd (hsum ▸ dvd_add h1 h2)
      rw [if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

private lemma substPow_prod {R : Type*} [CommSemiring R] {ι : Type*} (k : ℕ) (hk : 1 ≤ k)
    (s : Finset ι) (f : ι → PowerSeries R) :
    substPow k (∏ i ∈ s, f i) = ∏ i ∈ s, substPow k (f i) := by
  induction s using Finset.induction with
  | empty => simp [substPow_one k hk]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, substPow_mul k hk, ih, Finset.prod_insert ha]

private lemma substPow_substPow {R : Type*} [CommSemiring R] (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (f : PowerSeries R) :
    substPow a (substPow b f) = substPow (a * b) f := by
  ext n
  simp only [coeff_substPow]
  by_cases hab : a * b ∣ n
  · obtain ⟨q, rfl⟩ := hab
    have h1 : a ∣ a * b * q := ⟨b * q, by ring⟩
    have hdiv : a * b * q / a = b * q := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    rw [if_pos h1, hdiv, if_pos (dvd_mul_right b q), if_pos (dvd_mul_right (a * b) q),
      Nat.mul_div_cancel_left q (by omega), Nat.mul_div_cancel_left q (by positivity)]
  · rw [if_neg hab]
    by_cases h1 : a ∣ n
    · rw [if_pos h1]
      have h2 : ¬ b ∣ n / a := by
        rintro ⟨q, hq⟩
        exact hab ⟨q, by
          have := Nat.mul_div_cancel' h1
          rw [hq] at this; linarith⟩
      rw [if_neg h2]
    · rw [if_neg h1]

private lemma sq_eq_substPow_two (f : PowerSeries (ZMod 2)) : f ^ 2 = substPow 2 f := by
  ext n
  rw [sq, PowerSeries.coeff_mul, coeff_substPow]
  let S := HasAntidiagonal.antidiagonal n
  let Slt := S.filter fun x : ℕ × ℕ => x.1 < x.2
  let Sgt := S.filter fun x : ℕ × ℕ => x.2 < x.1
  let Seq := S.filter fun x : ℕ × ℕ => x.1 = x.2
  have hun : S = Slt ∪ Sgt ∪ Seq := by
    ext x
    simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      rcases lt_trichotomy x.1 x.2 with h | h | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl (Or.inr ⟨hx, h⟩)
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  have hd1 : Disjoint Slt Sgt := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
  have hd2 : Disjoint (Slt ∪ Sgt) Seq := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> omega
  rw [show HasAntidiagonal.antidiagonal n = S from rfl, hun,
    Finset.sum_union hd2, Finset.sum_union hd1]
  have hswap : (∑ x ∈ Sgt, PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 f) =
      ∑ x ∈ Slt, PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 f := by
    refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Slt, Sgt, S, Finset.mem_filter] at hx ⊢
      have hsum : x.1 + x.2 = n := by simpa using hx.1
      exact ⟨by simpa using (by omega : x.2 + x.1 = n), hx.2⟩
    · intro x₁ _ x₂ _ h
      exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
    · intro y hy
      simp only [Slt, Sgt, S, Finset.mem_filter] at hy ⊢
      have hsum : y.1 + y.2 = n := by simpa using hy.1
      exact ⟨(y.2, y.1), ⟨by simpa using (by omega : y.2 + y.1 = n), hy.2⟩, rfl⟩
    · intro x _; ring
  rw [hswap, zmod2_add_self, zero_add]
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2]
    have hseq : Seq = {(n / 2, n / 2)} := by
      ext x
      simp only [Seq, S, Finset.mem_filter, Finset.mem_singleton, Prod.ext_iff]
      constructor
      · rintro ⟨hx, heq⟩
        have hsum : x.1 + x.2 = n := by simpa using hx
        omega
      · rintro ⟨h1, h2'⟩
        refine ⟨by simpa using (by omega : x.1 + x.2 = n), by omega⟩
    rw [hseq, Finset.sum_singleton, zmod2_mul_self]
  · rw [if_neg h2]
    have hseq : Seq = ∅ := by
      ext x
      simp only [Seq, S, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hx heq
      have hsum : x.1 + x.2 = n := by simpa using hx
      exact h2 ⟨x.1, by omega⟩
    rw [hseq, Finset.sum_empty]

private noncomputable def oddHalf {R : Type*} [CommSemiring R] (f : PowerSeries R) :
    PowerSeries R :=
  PowerSeries.mk fun n => PowerSeries.coeff (2 * n + 1) f

private lemma coeff_oddHalf {R : Type*} [CommSemiring R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (oddHalf f) = PowerSeries.coeff (2 * n + 1) f :=
  PowerSeries.coeff_mk n _

private lemma oddHalf_substPow_two_mul {R : Type*} [CommSemiring R] (A B : PowerSeries R) :
    oddHalf (substPow 2 A * B) = A * oddHalf B := by
  ext n
  rw [coeff_oddHalf, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  rw [← Finset.sum_filter_of_ne (p := fun x : ℕ × ℕ => 2 ∣ x.1)]
  · symm
    refine Finset.sum_bij (fun x _ => (2 * x.1, 2 * x.2 + 1)) ?_ ?_ ?_ ?_
    · intro x hx
      have hsum : x.1 + x.2 = n := by simpa using hx
      exact Finset.mem_filter.mpr ⟨by simpa using (by omega : 2 * x.1 + (2 * x.2 + 1) = 2 * n + 1),
        dvd_mul_right 2 x.1⟩
    · intro x₁ _ x₂ _ h
      have h1 : 2 * x₁.1 = 2 * x₂.1 := congr_arg Prod.fst h
      have h2 : 2 * x₁.2 + 1 = 2 * x₂.2 + 1 := congr_arg Prod.snd h
      exact Prod.ext (by omega) (by omega)
    · intro y hy
      rw [Finset.mem_filter] at hy
      have hsum : y.1 + y.2 = 2 * n + 1 := by simpa using hy.1
      obtain ⟨a, ha⟩ := hy.2
      refine ⟨(a, y.2 / 2), by simpa using (by omega : a + y.2 / 2 = n), Prod.ext (by omega) (by omega)⟩
    · intro x _
      simp only [coeff_substPow, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ (by omega : 0 < 2),
        coeff_oddHalf]
  · intro x _ hne
    simp only [coeff_substPow] at hne
    by_contra h; simp [h] at hne

/-! ### Part 2: `oddHalf Sig = substPow 4 psi` -/

private def tri (j : ℕ) : ℕ := j * (j + 1) / 2

private lemma two_mul_tri (j : ℕ) : 2 * tri j = j * (j + 1) := by
  unfold tri
  have hev : Even (j * (j + 1)) := Nat.even_mul_succ_self j
  obtain ⟨m, hm⟩ := hev
  omega

private lemma odd_sq_eq_tri (j : ℕ) : (2 * j + 1) ^ 2 = 8 * tri j + 1 := by
  have h := two_mul_tri j
  nlinarith

private noncomputable def psi : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if ∃ j : ℕ, tri j = n then 1 else 0

private lemma coeff_psi (n : ℕ) :
    PowerSeries.coeff n psi = if ∃ j : ℕ, tri j = n then 1 else 0 :=
  PowerSeries.coeff_mk n _

private lemma odd_sigma_odd_iff_isSquare {u : ℕ} (hu : Odd u) :
    Odd (ArithmeticFunction.sigma 1 u) ↔ IsSquare u := by
  have hu_pos : 0 < u := hu.pos
  rw [ArithmeticFunction.sigma_one_apply]
  have hpair : ∀ s : Finset ℕ, (∀ d ∈ s, d ∣ u ∧ u / d ∈ s ∧ u / d ≠ d) →
      Even (∑ d ∈ s, d) := by
    intro s hs
    have hsplit : s = (s.filter fun d => d < u / d) ∪ (s.filter fun d => u / d < d) := by
      ext d
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hd
        have hne := (hs d hd).2.2
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inr ⟨hd, h⟩
        · exact Or.inl ⟨hd, h⟩
      · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
    have hdisj : Disjoint (s.filter fun d => d < u / d) (s.filter fun d => u / d < d) := by
      rw [Finset.disjoint_filter]; intro d _ h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hbij : ∑ d ∈ s.filter (fun d => u / d < d), d =
        ∑ d ∈ s.filter (fun d => d < u / d), (u / d) := by
      symm
      refine Finset.sum_bij (fun d _ => u / d) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter] at hd ⊢
        have hmul : d * (u / d) = u := Nat.mul_div_cancel' (hs d hd.1).1
        have hq : 0 < u / d := by nlinarith
        have hinv : u / (u / d) = d := by
          calc u / (u / d) = (d * (u / d)) / (u / d) := by rw [hmul]
            _ = d := Nat.mul_div_cancel d hq
        exact ⟨(hs d hd.1).2.1, by omega⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [Finset.mem_filter] at hd₁ hd₂
        have h1 : d₁ * (u / d₁) = u := Nat.mul_div_cancel' (hs d₁ hd₁.1).1
        have h2 : d₂ * (u / d₂) = u := Nat.mul_div_cancel' (hs d₂ hd₂.1).1
        rw [heq] at h1
        have hq : 0 < u / d₂ := by nlinarith
        exact Nat.eq_of_mul_eq_mul_right hq (h1.trans h2.symm)
      · intro b hb
        simp only [Finset.mem_filter] at hb
        have hmul : b * (u / b) = u := Nat.mul_div_cancel' (hs b hb.1).1
        have hq : 0 < u / b := by nlinarith
        have hinv : u / (u / b) = b := by
          calc u / (u / b) = (b * (u / b)) / (u / b) := by rw [hmul]
            _ = b := Nat.mul_div_cancel b hq
        exact ⟨u / b, Finset.mem_filter.mpr ⟨(hs b hb.1).2.1, by omega⟩, hinv⟩
      · intro _ _; rfl
    rw [hbij, ← Finset.sum_add_distrib]
    have hsum_even : ∀ t : Finset ℕ, (∀ d ∈ t, Even (d + u / d)) → Even (∑ d ∈ t, (d + u / d)) := by
      intro t ht
      induction t using Finset.induction with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha]
        exact (ht a (Finset.mem_insert_self a t)).add
          (ih fun d hd => ht d (Finset.mem_insert_of_mem hd))
    refine hsum_even _ fun d hd => ?_
    simp only [Finset.mem_filter] at hd
    have hdo : Odd d := hu.of_dvd_nat (hs d hd.1).1
    have hqo : Odd (u / d) := hu.of_dvd_nat (Nat.div_dvd_of_dvd (hs d hd.1).1)
    exact hdo.add_odd hqo
  by_cases hsq : IsSquare u
  · simp only [hsq, iff_true]
    obtain ⟨r, rfl⟩ := hsq
    have hr_odd : Odd r := hu.of_dvd_nat ⟨r, rfl⟩
    have hr_mem : r ∈ (r * r).divisors := Nat.mem_divisors.mpr ⟨⟨r, rfl⟩, by positivity⟩
    rw [← Finset.add_sum_erase _ _ hr_mem]
    have hev : Even (∑ d ∈ (r * r).divisors.erase r, d) := by
      refine hpair _ fun d hd => ?_
      have hd_mem := Finset.mem_of_mem_erase hd
      have hd_ne := Finset.ne_of_mem_erase hd
      have hdvd := Nat.dvd_of_mem_divisors hd_mem
      have hmul : d * (r * r / d) = r * r := Nat.mul_div_cancel' hdvd
      have hq_mem : r * r / d ∈ (r * r).divisors :=
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, by positivity⟩
      have hq_ne_r : r * r / d ≠ r := by
        intro hqr; rw [hqr] at hmul
        exact hd_ne (Nat.eq_of_mul_eq_mul_right hr_odd.pos hmul)
      have hq_ne_d : r * r / d ≠ d := by
        intro hqd; rw [hqd] at hmul; exact hd_ne (by nlinarith)
      exact ⟨hdvd, Finset.mem_erase.mpr ⟨hq_ne_r, hq_mem⟩, hq_ne_d⟩
    exact hr_odd.add_even hev
  · simp only [hsq, iff_false, Nat.not_odd_iff_even]
    refine hpair _ fun d hd => ?_
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hmul : d * (u / d) = u := Nat.mul_div_cancel' hdvd
    have hq_mem : u / d ∈ u.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, by omega⟩
    have hq_ne_d : u / d ≠ d := by
      intro hqd; rw [hqd] at hmul; exact hsq ⟨d, hmul.symm⟩
    exact ⟨hdvd, hq_mem, hq_ne_d⟩

private lemma oddHalf_Sig : oddHalf Sig = substPow 4 psi := by
  ext n
  rw [coeff_oddHalf, coeff_substPow, Sig, OMA.S_oeis_a192718.Sigma, PowerSeries.coeff_mk,
    if_neg (by omega)]
  have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
  have hiff : IsSquare (2 * n + 1) ↔ 4 ∣ n ∧ ∃ j : ℕ, tri j = n / 4 := by
    constructor
    · rintro ⟨r, hr⟩
      have hro : Odd r := by
        rcases Nat.even_or_odd r with ⟨k, rfl⟩ | h
        · have : 2 ∣ 2 * n + 1 := ⟨2 * k * k, by linarith⟩
          omega
        · exact h
      obtain ⟨j, rfl⟩ := hro
      have hsq : (2 * j + 1) ^ 2 = 2 * n + 1 := by linarith
      rw [odd_sq_eq_tri] at hsq
      have hn4 : n = 4 * tri j := by omega
      exact ⟨⟨tri j, hn4⟩, j, by rw [hn4, Nat.mul_div_cancel_left _ (by omega)]⟩
    · rintro ⟨⟨q, hq⟩, j, hj⟩
      rw [hq, Nat.mul_div_cancel_left q (by omega)] at hj
      refine ⟨2 * j + 1, ?_⟩
      have hsq := odd_sq_eq_tri j
      nlinarith
  by_cases h4 : 4 ∣ n
  · rw [if_pos h4, coeff_psi]
    by_cases htri : ∃ j : ℕ, tri j = n / 4
    · rw [if_pos htri]
      have ho : Odd (ArithmeticFunction.sigma 1 (2 * n + 1)) :=
        (odd_sigma_odd_iff_isSquare hodd).mpr (hiff.mpr ⟨h4, htri⟩)
      exact ho.natCast_zmod_two
    · rw [if_neg htri]
      have he : Even (ArithmeticFunction.sigma 1 (2 * n + 1)) := by
        rw [← Nat.not_odd_iff_even, odd_sigma_odd_iff_isSquare hodd]
        intro hsq; exact htri (hiff.mp hsq).2
      exact he.natCast_zmod_two
  · rw [if_neg h4]
    have he : Even (ArithmeticFunction.sigma 1 (2 * n + 1)) := by
      rw [← Nat.not_odd_iff_even, odd_sigma_odd_iff_isSquare hodd]
      intro hsq; exact h4 (hiff.mp hsq).1
    exact he.natCast_zmod_two

/-! ### Part 3: Reduction of `coeff (16 * m + 15) g = 0` to `oddHalf (Sig * psi) = 0` -/

private lemma coeff_16m15_eq_zero_of_oddHalf_Sig_psi
    (hodd_sp : oddHalf (Sig * psi) = 0)
    (g : PowerSeries (ZMod 2)) (hg : Sig * g = 1) (m : ℕ) :
    PowerSeries.coeff (16 * m + 15) g = 0 := by
  have hSg : substPow 2 Sig * g = Sig := by
    rw [← sq_eq_substPow_two, sq, mul_assoc, hg, mul_one]
  have h1 : oddHalf g = substPow 4 psi * g := by
    have ho := congr_arg oddHalf hSg
    rw [oddHalf_substPow_two_mul, oddHalf_Sig] at ho
    calc oddHalf g = 1 * oddHalf g := (one_mul _).symm
      _ = (g * Sig) * oddHalf g := by rw [mul_comm g Sig, hg]
      _ = g * (Sig * oddHalf g) := mul_assoc _ _ _
      _ = g * substPow 4 psi := by rw [ho]
      _ = substPow 4 psi * g := mul_comm _ _
  have h4eq : substPow 4 psi = substPow 2 (substPow 2 psi) :=
    (substPow_substPow 2 2 (by omega) (by omega) psi).symm
  have h2 : oddHalf (oddHalf g) = substPow 2 psi * substPow 4 psi * g := by
    rw [h1, h4eq, oddHalf_substPow_two_mul, h1, ← h4eq, mul_assoc]
  have h3 : oddHalf (oddHalf (oddHalf g)) = substPow 2 (psi * substPow 2 psi) * (psi * g) := by
    have h42 : substPow 2 psi * substPow 4 psi = substPow 2 (psi * substPow 2 psi) := by
      rw [substPow_mul 2 (by omega), substPow_substPow 2 2 (by omega) (by omega)]
    rw [h2, h42, oddHalf_substPow_two_mul, h1]
    calc psi * substPow 2 psi * (substPow 4 psi * g)
        = (substPow 2 psi * substPow 4 psi) * (psi * g) := by ring
      _ = substPow 2 (psi * substPow 2 psi) * (psi * g) := by rw [h42]
  have h4 : oddHalf (oddHalf (oddHalf (oddHalf g))) =
      (psi * substPow 2 psi) * oddHalf (psi * g) := by
    rw [h3, oddHalf_substPow_two_mul]
  have hpg : oddHalf (psi * g) = 0 := by
    have hSpg : substPow 2 Sig * (psi * g) = Sig * psi := by
      calc substPow 2 Sig * (psi * g)
          = (substPow 2 Sig * g) * psi := by ring
        _ = Sig * psi := by rw [hSg]
    have ho := congr_arg oddHalf hSpg
    rw [oddHalf_substPow_two_mul, hodd_sp] at ho
    calc oddHalf (psi * g) = 1 * oddHalf (psi * g) := (one_mul _).symm
      _ = (g * Sig) * oddHalf (psi * g) := by rw [mul_comm g Sig, hg]
      _ = g * (Sig * oddHalf (psi * g)) := mul_assoc _ _ _
      _ = g * 0 := by rw [ho]
      _ = 0 := mul_zero _
  rw [hpg, mul_zero] at h4
  have hc := congr_arg (PowerSeries.coeff m) h4
  simp only [coeff_oddHalf, map_zero] at hc
  have hidx : 2 * (2 * (2 * (2 * m + 1) + 1) + 1) + 1 = 16 * m + 15 := by omega
  rwa [hidx] at hc

/-! ### Part 4: Formal Euler logarithmic derivative of `PowerSeries.pentagonalSeries` -/

private noncomputable def thetaOp {R : Type*} [CommRing R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => (n : R) * PowerSeries.coeff n f

private lemma coeff_thetaOp {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (thetaOp f) = (n : R) * PowerSeries.coeff n f :=
  PowerSeries.coeff_mk n _

private lemma thetaOp_mul {R : Type*} [CommRing R] (f g : PowerSeries R) :
    thetaOp (f * g) = thetaOp f * g + f * thetaOp g := by
  ext n
  rw [coeff_thetaOp, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hsum : x.1 + x.2 = n := by simpa using hx
  rw [coeff_thetaOp, coeff_thetaOp, ← hsum, Nat.cast_add]
  ring

private lemma thetaOp_cube_zmod2 (f : PowerSeries (ZMod 2)) :
    thetaOp (f ^ 3) = f ^ 2 * thetaOp f := by
  rw [show f ^ 3 = f * (f * f) by ring, thetaOp_mul, thetaOp_mul]
  have hring : thetaOp f * (f * f) + f * (thetaOp f * f + f * thetaOp f) =
      f ^ 2 * thetaOp f + (f ^ 2 * thetaOp f + f ^ 2 * thetaOp f) := by ring
  rw [hring]
  ext n
  rw [map_add, map_add, zmod2_add_self, add_zero]

private noncomputable def geom (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if k ∣ n then 1 else 0

private lemma one_sub_X_pow_mul_geom (k : ℕ) (hk : 1 ≤ k) :
    ((1 : PowerSeries ℤ) - X ^ k) * geom k = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_comm (X ^ k), PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_one, geom, PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · subst hn
    rw [if_pos (dvd_zero k), if_neg (by omega), sub_zero, if_pos rfl]
  · rw [if_neg hn]
    by_cases hle : k ≤ n
    · rw [if_pos hle, PowerSeries.coeff_mk]
      have hiff : k ∣ n ↔ k ∣ n - k := by
        constructor
        · rintro ⟨q, hq⟩
          cases q with
          | zero => simp at hq; exact absurd hq hn
          | succ q => exact ⟨q, by rw [Nat.mul_succ] at hq; omega⟩
        · rintro ⟨q, hq⟩; exact ⟨q + 1, by rw [Nat.mul_succ]; omega⟩
      by_cases hd : k ∣ n
      · rw [if_pos hd, if_pos (hiff.mp hd), sub_self]
      · rw [if_neg hd, if_neg (fun h => hd (hiff.mpr h)), sub_self]
    · rw [if_neg hle, sub_zero, if_neg]
      rintro ⟨q, hq⟩
      cases q with
      | zero => simp at hq; exact absurd hq hn
      | succ q => rw [Nat.mul_succ] at hq; omega

private noncomputable def divSeries (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if 0 < n ∧ k ∣ n then (k : ℤ) else 0

private lemma thetaOp_one_sub_X_pow_mul_geom (k : ℕ) (hk : 1 ≤ k) :
    thetaOp ((1 : PowerSeries ℤ) - X ^ k) * geom k = - divSeries k := by
  have hth : thetaOp ((1 : PowerSeries ℤ) - X ^ k) = - (C (k : ℤ) * X ^ k) := by
    ext n
    rw [coeff_thetaOp, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    by_cases hn : n = k
    · subst hn; rw [if_neg (by omega), if_pos rfl]; ring
    · rw [if_neg hn]
      by_cases h0 : n = 0
      · subst h0; simp
      · rw [if_neg h0]; simp
  rw [hth, neg_mul, mul_assoc, mul_comm (X ^ k), ← mul_assoc]
  ext n
  rw [map_neg, map_neg, PowerSeries.coeff_mul_X_pow', divSeries, PowerSeries.coeff_mk]
  by_cases hle : k ≤ n
  · rw [if_pos hle, PowerSeries.coeff_C_mul, geom, PowerSeries.coeff_mk]
    have hiff : (0 < n ∧ k ∣ n) ↔ k ∣ n - k := by
      constructor
      · rintro ⟨_, ⟨q, hq⟩⟩
        cases q with
        | zero => simp at hq; omega
        | succ q => exact ⟨q, by rw [Nat.mul_succ] at hq; omega⟩
      · rintro ⟨q, hq⟩; exact ⟨by omega, q + 1, by rw [Nat.mul_succ]; omega⟩
    by_cases hd : k ∣ n - k
    · rw [if_pos hd, if_pos (hiff.mpr hd), mul_one]
    · rw [if_neg hd, if_neg (fun h => hd (hiff.mp h)), mul_zero]
  · rw [if_neg hle, if_neg]
    rintro ⟨hpos, ⟨q, hq⟩⟩
    cases q with
    | zero => simp at hq; omega
    | succ q => rw [Nat.mul_succ] at hq; omega

private lemma thetaOp_prod_one_sub (s : Finset ℕ) :
    thetaOp (∏ i ∈ s, ((1 : PowerSeries ℤ) - X ^ (i + 1))) =
      -(∏ i ∈ s, ((1 : PowerSeries ℤ) - X ^ (i + 1))) * ∑ i ∈ s, divSeries (i + 1) := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, mul_zero]
    ext n; rw [coeff_thetaOp, PowerSeries.coeff_one, map_zero]
    by_cases hn : n = 0 <;> simp [hn]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, thetaOp_mul, ih]
    set P := ∏ i ∈ s, ((1 : PowerSeries ℤ) - X ^ (i + 1))
    set A := (1 : PowerSeries ℤ) - X ^ (a + 1)
    have hAg : A * geom (a + 1) = 1 := one_sub_X_pow_mul_geom (a + 1) (by omega)
    have hth : thetaOp A * geom (a + 1) = - divSeries (a + 1) :=
      thetaOp_one_sub_X_pow_mul_geom (a + 1) (by omega)
    have hterm : thetaOp A * P = -(A * P) * divSeries (a + 1) := by
      calc thetaOp A * P = thetaOp A * (1 * P) := by rw [one_mul]
        _ = thetaOp A * ((A * geom (a + 1)) * P) := by rw [hAg]
        _ = (thetaOp A * geom (a + 1)) * (A * P) := by ring
        _ = (- divSeries (a + 1)) * (A * P) := by rw [hth]
        _ = -(A * P) * divSeries (a + 1) := by ring
    rw [hterm]
    ring

private lemma thetaOp_pentagonal_int :
    thetaOp (PowerSeries.pentagonalSeries ℤ) =
      - PowerSeries.pentagonalSeries ℤ *
        PowerSeries.mk fun m => if m = 0 then 0 else (ArithmeticFunction.sigma 1 m : ℤ) := by
  ext n
  have h1 : ∀ᶠ s : Finset ℕ in Filter.atTop,
      ∀ d ≤ n, PowerSeries.coeff d (∏ i ∈ s, ((1 : PowerSeries ℤ) - X ^ (i + 1))) =
        PowerSeries.coeff d (PowerSeries.pentagonalSeries ℤ) := by
    have hall : ∀ d ∈ Finset.range (n + 1), ∀ᶠ s : Finset ℕ in Filter.atTop,
        PowerSeries.coeff d (∏ i ∈ s, ((1 : PowerSeries ℤ) - X ^ (i + 1))) =
          PowerSeries.coeff d (PowerSeries.pentagonalSeries ℤ) :=
      fun d _ => PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ d
    filter_upwards [(Finset.eventually_all (Finset.range (n + 1))).mpr hall] with s hs d hd
    exact hs d (Finset.mem_range.mpr (by omega))
  have h2 : ∀ᶠ s : Finset ℕ in Filter.atTop, Finset.range n ⊆ s :=
    Filter.eventually_atTop.mpr ⟨Finset.range n, fun _ hs => hs⟩
  obtain ⟨s, hs1, hs2⟩ := (h1.and h2).exists
  have hfin := congr_arg (PowerSeries.coeff n) (thetaOp_prod_one_sub s)
  rw [coeff_thetaOp, hs1 n le_rfl] at hfin
  rw [coeff_thetaOp, hfin, neg_mul, neg_mul, map_neg, map_neg,
    PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  have hsum : x.1 + x.2 = n := by simpa using hx
  rw [hs1 x.1 (by omega)]
  congr 1
  rw [map_sum, PowerSeries.coeff_mk]
  by_cases hx2 : x.2 = 0
  · rw [hx2, if_pos rfl]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [divSeries]
  · rw [if_neg hx2, ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
    have hdiv_sub : ∀ d ∈ x.2.divisors, d - 1 ∈ s := by
      intro d hd
      have hpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hle : d ≤ x.2 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
      exact hs2 (Finset.mem_range.mpr (by omega))
    rw [← Finset.sum_filter_of_ne (p := fun i => 0 < x.2 ∧ (i + 1) ∣ x.2)]
    · refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi
        exact Nat.mem_divisors.mpr ⟨hi.2.2, hx2⟩
      · intro i₁ _ i₂ _ h; omega
      · intro d hd
        have hpos : 0 < d := Nat.pos_of_mem_divisors hd
        exact ⟨d - 1, Finset.mem_filter.mpr ⟨hdiv_sub d hd, by omega, by
          rw [Nat.sub_add_cancel hpos]; exact Nat.dvd_of_mem_divisors hd⟩, Nat.sub_add_cancel hpos⟩
      · intro i hi
        rw [Finset.mem_filter] at hi
        simp [divSeries, hi.2.1, hi.2.2]
    · intro i _ hne
      simp only [divSeries, PowerSeries.coeff_mk] at hne
      by_contra h; exact hne (if_neg h)

private lemma oddHalf_Sig_mul_pentagonal_cube :
    oddHalf (Sig * (PowerSeries.pentagonalSeries (ZMod 2)) ^ 3) = 0 := by
  let E2 := PowerSeries.pentagonalSeries (ZMod 2)
  have hE2_map : PowerSeries.map (Int.castRingHom (ZMod 2)) (PowerSeries.pentagonalSeries ℤ) = E2 := by
    ext n
    rw [PowerSeries.coeff_map]
    by_cases hm : n ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := hm
      rw [PowerSeries.coeff_pentagonalSeries_pentagonal, PowerSeries.coeff_pentagonalSeries_pentagonal]
      simp
    · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hm,
        PowerSeries.coeff_pentagonalSeries_eq_zero (ZMod 2) hm, map_zero]
  have hthE2 : thetaOp E2 = E2 * (Sig + 1) := by
    have hmap := congr_arg (PowerSeries.map (Int.castRingHom (ZMod 2))) thetaOp_pentagonal_int
    have hlhs : PowerSeries.map (Int.castRingHom (ZMod 2)) (thetaOp (PowerSeries.pentagonalSeries ℤ)) =
        thetaOp E2 := by
      ext n
      rw [PowerSeries.coeff_map, coeff_thetaOp, coeff_thetaOp, ← hE2_map, PowerSeries.coeff_map]
      simp
    have hS : PowerSeries.map (Int.castRingHom (ZMod 2))
        (PowerSeries.mk fun m => if m = 0 then 0 else (ArithmeticFunction.sigma 1 m : ℤ)) =
        Sig + 1 := by
      ext n
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, map_add, Sig, OMA.S_oeis_a192718.Sigma,
        PowerSeries.coeff_mk, PowerSeries.coeff_one]
      by_cases hn : n = 0
      · subst hn; simp [zmod2_add_self]
      · simp [hn]
    rw [hlhs, map_mul, map_neg, hE2_map, hS] at hmap
    have hneg : -(E2) = E2 := by
      ext n; rw [map_neg]; exact zmod2_neg_eq _
    rwa [hneg] at hmap
  have hth3 : thetaOp (E2 ^ 3) = E2 ^ 3 * (Sig + 1) := by
    rw [thetaOp_cube_zmod2, hthE2]; ring
  have hSE3 : Sig * E2 ^ 3 = E2 ^ 3 + thetaOp (E2 ^ 3) := by
    have h1 : E2 ^ 3 * (Sig + 1) = Sig * E2 ^ 3 + E2 ^ 3 := by ring
    rw [h1] at hth3
    ext n
    have hc := congr_arg (PowerSeries.coeff n) hth3
    simp only [map_add] at hc ⊢
    rw [hc]
    have : ∀ a b : ZMod 2, a = b + (a + b) := by intro a b; fin_cases a <;> fin_cases b <;> rfl
    exact this _ _
  ext n
  rw [coeff_oddHalf, hSE3, map_add, coeff_thetaOp, map_zero]
  have hodd : Odd (2 * n + 1) := ⟨n, rfl⟩
  have hodd2 : ((2 * n + 1 : ℕ) : ZMod 2) = 1 := hodd.natCast_zmod_two
  rw [hodd2, one_mul, zmod2_add_self]

/-! ### Part 5: Algebraic Jacobi Triple Product (`psi = E2 ^ 3` in `PowerSeries (ZMod 2)`) -/

private abbrev R2 := AddMonoidAlgebra ℤ (ℤ × ℤ)

private noncomputable def zm (m r : ℤ) : R2 := AddMonoidAlgebra.single (m, r) 1

private lemma zm_mul (m₁ r₁ m₂ r₂ : ℤ) : zm m₁ r₁ * zm m₂ r₂ = zm (m₁ + m₂) (r₁ + r₂) := by
  simp only [zm, AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, mul_one]

private lemma zm_zero : zm 0 0 = 1 := rfl

private lemma coeff_zm_mul (m₀ r₀ : ℤ) (p : R2) (m r : ℤ) :
    (zm m₀ r₀ * p).coeff (m, r) = p.coeff (m - m₀, r - r₀) := by
  unfold zm
  rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  congr 1; ext <;> (dsimp; ring)

private noncomputable def PN (N : ℕ) : R2 :=
  ∏ k ∈ Finset.range N, (1 + zm 1 (2 * (k : ℤ) + 1)) * (1 + zm (-1) (2 * (k : ℤ) + 1))

private lemma PN_step (N : ℕ) :
    PN (N + 1) =
      PN N + zm 1 (2 * (N : ℤ) + 1) * PN N + zm (-1) (2 * (N : ℤ) + 1) * PN N +
        zm 0 (4 * (N : ℤ) + 2) * PN N := by
  have hexp :
      (1 + zm 1 (2 * (N : ℤ) + 1)) * (1 + zm (-1) (2 * (N : ℤ) + 1)) =
      1 + zm 1 (2 * (N : ℤ) + 1) + zm (-1) (2 * (N : ℤ) + 1) + zm 0 (4 * (N : ℤ) + 2) := by
    have hm : zm 1 (2 * (N : ℤ) + 1) * zm (-1) (2 * (N : ℤ) + 1) = zm 0 (4 * (N : ℤ) + 2) := by
      rw [zm_mul, show (1 : ℤ) + (-1) = 0 by ring,
        show (2 * (N : ℤ) + 1) + (2 * (N : ℤ) + 1) = 4 * (N : ℤ) + 2 by ring]
    linear_combination hm
  change (∏ k ∈ Finset.range (N + 1), _) = _
  rw [Finset.prod_range_succ, hexp]
  change PN N * _ = _
  ring

private lemma PN_support_bound (N : ℕ) :
    ∀ x : ℤ × ℤ, (PN N).coeff x ≠ 0 → x.1 ^ 2 ≤ x.2 ∧ |x.1| ≤ (N : ℤ) := by
  induction N with
  | zero =>
    rintro ⟨m, r⟩ hx
    change (1 : R2).coeff (m, r) ≠ 0 at hx
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hx
    by_cases h0 : (0, 0) = (m, r)
    · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; norm_num
    · exact absurd (if_neg h0) hx
  | succ N ih =>
    rintro ⟨m, r⟩ hx
    rw [PN_step] at hx
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_zm_mul] at hx
    dsimp only
    by_cases h0 : (PN N).coeff (m, r) ≠ 0
    · obtain ⟨hsq, habs⟩ := ih (m, r) h0
      exact ⟨hsq, le_trans habs (by omega)⟩
    · by_cases h1 : (PN N).coeff (m - 1, r - (2 * (N : ℤ) + 1)) ≠ 0
      · obtain ⟨hsq, habs⟩ := ih _ h1
        dsimp only at hsq habs
        rw [abs_le] at habs ⊢
        exact ⟨by nlinarith, by omega, by omega⟩
      · by_cases h2 : (PN N).coeff (m - (-1), r - (2 * (N : ℤ) + 1)) ≠ 0
        · obtain ⟨hsq, habs⟩ := ih _ h2
          dsimp only at hsq habs
          rw [abs_le] at habs ⊢
          exact ⟨by nlinarith, by omega, by omega⟩
        · by_cases h3 : (PN N).coeff (m - 0, r - (4 * (N : ℤ) + 2)) ≠ 0
          · obtain ⟨hsq, habs⟩ := ih _ h3
            dsimp only at hsq habs
            rw [abs_le] at habs ⊢
            exact ⟨by nlinarith, by omega, by omega⟩
          · push Not at h0 h1 h2 h3
            rw [h0, h1, h2, h3] at hx; simp at hx

private lemma PN_eq_zero_of_lt_sq (N : ℕ) (m r : ℤ) (h : r < m ^ 2) :
    (PN N).coeff (m, r) = 0 := by
  by_contra hne
  have := (PN_support_bound N (m, r) hne).1
  dsimp only at this
  omega

private lemma PN_stable {N M : ℕ} (hNM : N ≤ M) (m r : ℤ) (hr : r < 2 * (N : ℤ) + 1) :
    (PN M).coeff (m, r) = (PN N).coeff (m, r) := by
  induction M, hNM using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [PN_step]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_zm_mul]
    rw [PN_eq_zero_of_lt_sq k (m - 1) (r - (2 * (k : ℤ) + 1)) (by nlinarith),
      PN_eq_zero_of_lt_sq k (m - (-1)) (r - (2 * (k : ℤ) + 1)) (by nlinarith),
      PN_eq_zero_of_lt_sq k (m - 0) (r - (4 * (k : ℤ) + 2)) (by nlinarith),
      add_zero, add_zero, add_zero, ih]

private noncomputable def cZ (m r : ℤ) : ℤ := (PN (r.toNat + 1)).coeff (m, r)

private lemma PN_eq_cZ (N : ℕ) (m r : ℤ) (hr : r < 2 * (N : ℤ) + 1) :
    (PN N).coeff (m, r) = cZ m r := by
  unfold cZ
  by_cases h0 : r < 0
  · rw [PN_eq_zero_of_lt_sq N m r (by nlinarith),
      PN_eq_zero_of_lt_sq (r.toNat + 1) m r (by nlinarith)]
  · push Not at h0
    set M := max N (r.toNat + 1)
    have h1 : (PN M).coeff (m, r) = (PN N).coeff (m, r) := PN_stable (le_max_left _ _) m r hr
    have h2 : (PN M).coeff (m, r) = (PN (r.toNat + 1)).coeff (m, r) :=
      PN_stable (le_max_right _ _) m r (by omega)
    exact h1.symm.trans h2

private lemma cZ_zero_of_lt_sq (m r : ℤ) (h : r < m ^ 2) : cZ m r = 0 :=
  PN_eq_zero_of_lt_sq _ m r h

private def shiftAdd : (ℤ × ℤ) →+ (ℤ × ℤ) where
  toFun x := (x.1, x.2 + 2 * x.1)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> (simp; try ring)

private noncomputable def shiftR2 : R2 →+* R2 :=
  AddMonoidAlgebra.mapDomainRingHom ℤ shiftAdd

private lemma shiftR2_zm (m r : ℤ) : shiftR2 (zm m r) = zm m (r + 2 * m) := by
  simp [shiftR2, zm, shiftAdd]

private lemma shiftR2_apply (p : R2) (m r : ℤ) :
    (shiftR2 p).coeff (m, r) = p.coeff (m, r - 2 * m) := by
  have hinv : shiftAdd (m, r - 2 * m) = (m, r) := by ext <;> simp [shiftAdd]
  have hinj : Function.Injective shiftAdd := by
    intro x y h
    change (x.1, x.2 + 2 * x.1) = (y.1, y.2 + 2 * y.1) at h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext h1 (by omega)
  change (Finsupp.mapDomain shiftAdd p.coeff) (m, r) = p.coeff (m, r - 2 * m)
  rw [← hinv, Finsupp.mapDomain_apply hinj]

private lemma PN_shift_identity (N : ℕ) (hN : 1 ≤ N) :
    zm 1 1 * (1 + zm (-1) (2 * (N : ℤ) - 1)) * shiftR2 (PN N) =
      (1 + zm 1 (2 * (N : ℤ) + 1)) * PN N := by
  unfold PN
  rw [Finset.prod_mul_distrib, map_mul, map_prod, map_prod]
  have hprod1 :
      (∏ k ∈ Finset.range N, shiftR2 (1 + zm 1 (2 * (k : ℤ) + 1))) =
        ∏ k ∈ Finset.range N, (1 + zm 1 (2 * ((k + 1 : ℕ) : ℤ) + 1)) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_add, map_one, shiftR2_zm]; push_cast; ring_nf
  have hprod2 :
      (∏ k ∈ Finset.range N, shiftR2 (1 + zm (-1) (2 * (k : ℤ) + 1))) =
        ∏ k ∈ Finset.range N, (1 + zm (-1) (2 * (k : ℤ) - 1)) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_add, map_one, shiftR2_zm]; ring_nf
  rw [hprod1, hprod2]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [Finset.prod_range_succ' (f := fun k => 1 + zm (-1) (2 * (k : ℤ) - 1)) M]
  have h0 : zm 1 1 * (1 + zm (-1) (2 * ((0 : ℕ) : ℤ) - 1)) = 1 + zm 1 1 := by
    rw [mul_add, mul_one, zm_mul]; ring_nf; rw [zm_zero]; ring
  have hA : (1 + zm 1 1) * (∏ k ∈ Finset.range (M + 1), (1 + zm 1 (2 * ((k + 1 : ℕ) : ℤ) + 1))) =
      (1 + zm 1 (2 * ((M + 1 : ℕ) : ℤ) + 1)) *
        (∏ k ∈ Finset.range (M + 1), (1 + zm 1 (2 * (k : ℤ) + 1))) := by
    rw [Finset.prod_range_succ (f := fun k => 1 + zm 1 (2 * ((k + 1 : ℕ) : ℤ) + 1)) M,
      Finset.prod_range_succ' (f := fun k => 1 + zm 1 (2 * (k : ℤ) + 1)) M]
    have hzero : 2 * ((0 : ℕ) : ℤ) + 1 = 1 := by norm_num
    rw [hzero]; push_cast; ring
  have hB : (1 + zm (-1) (2 * ((M + 1 : ℕ) : ℤ) - 1)) *
      (∏ k ∈ Finset.range M, (1 + zm (-1) (2 * ((k + 1 : ℕ) : ℤ) - 1))) =
      ∏ k ∈ Finset.range (M + 1), (1 + zm (-1) (2 * (k : ℤ) + 1)) := by
    rw [Finset.prod_range_succ (f := fun k => 1 + zm (-1) (2 * (k : ℤ) + 1)) M, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_; push_cast; ring_nf
    · push_cast; ring_nf
  calc zm 1 1 * (1 + zm (-1) (2 * ((M + 1 : ℕ) : ℤ) - 1)) *
        ((∏ k ∈ Finset.range (M + 1), (1 + zm 1 (2 * ((k + 1 : ℕ) : ℤ) + 1))) *
         ((∏ k ∈ Finset.range M, (1 + zm (-1) (2 * ((k + 1 : ℕ) : ℤ) - 1))) *
          (1 + zm (-1) (2 * ((0 : ℕ) : ℤ) - 1))))
      = (zm 1 1 * (1 + zm (-1) (2 * ((0 : ℕ) : ℤ) - 1))) *
        (∏ k ∈ Finset.range (M + 1), (1 + zm 1 (2 * ((k + 1 : ℕ) : ℤ) + 1))) *
        ((1 + zm (-1) (2 * ((M + 1 : ℕ) : ℤ) - 1)) *
         (∏ k ∈ Finset.range M, (1 + zm (-1) (2 * ((k + 1 : ℕ) : ℤ) - 1)))) := by ring
    _ = (1 + zm 1 1) *
        (∏ k ∈ Finset.range (M + 1), (1 + zm 1 (2 * ((k + 1 : ℕ) : ℤ) + 1))) *
        (∏ k ∈ Finset.range (M + 1), (1 + zm (-1) (2 * (k : ℤ) + 1))) := by rw [h0, hB]
    _ = (1 + zm 1 (2 * ((M + 1 : ℕ) : ℤ) + 1)) *
        ((∏ k ∈ Finset.range (M + 1), (1 + zm 1 (2 * (k : ℤ) + 1))) *
         (∏ k ∈ Finset.range (M + 1), (1 + zm (-1) (2 * (k : ℤ) + 1)))) := by rw [hA]; ring

private lemma cZ_shift (m r : ℤ) : cZ m r = cZ (m - 1) (r - (2 * m - 1)) := by
  let N : ℕ := max (r.toNat + 2) ((r - (2 * m - 1)).toNat + 2)
  have hN : 1 ≤ N := by omega
  have hId := congr_arg (fun p : R2 => p.coeff (m, r)) (PN_shift_identity N hN)
  have hL : zm 1 1 * (1 + zm (-1) (2 * (N : ℤ) - 1)) * shiftR2 (PN N) =
      zm 1 1 * shiftR2 (PN N) + zm 0 (2 * (N : ℤ)) * shiftR2 (PN N) := by
    rw [mul_add, mul_one, zm_mul, add_mul]; ring_nf
  have hR : (1 + zm 1 (2 * (N : ℤ) + 1)) * PN N = PN N + zm 1 (2 * (N : ℤ) + 1) * PN N := by
    rw [add_mul, one_mul]
  rw [hL, hR] at hId
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_zm_mul, shiftR2_apply] at hId
  have hzeroL : (PN N).coeff (m - 0, r - 2 * (N : ℤ) - 2 * (m - 0)) = 0 := by
    apply PN_eq_zero_of_lt_sq
    have hquad : -1 ≤ m ^ 2 + 2 * m := by nlinarith [sq_nonneg (m + 1)]
    have hNr : r < 2 * (N : ℤ) - 1 := by omega
    linarith
  have hzeroR : (PN N).coeff (m - 1, r - (2 * (N : ℤ) + 1)) = 0 := by
    apply PN_eq_zero_of_lt_sq
    have hNr : r < 2 * (N : ℤ) + 1 := by omega
    nlinarith
  rw [hzeroL, hzeroR, add_zero, add_zero] at hId
  have hsub : r - 1 - 2 * (m - 1) = r - (2 * m - 1) := by ring
  rw [hsub] at hId
  rw [← PN_eq_cZ N m r (by omega), ← PN_eq_cZ N (m - 1) (r - (2 * m - 1)) (by omega)]
  exact hId.symm

private lemma cZ_eq_cZ0 (m r : ℤ) : cZ m r = cZ 0 (r - m ^ 2) := by
  induction m using Int.induction_on generalizing r with
  | zero => simp
  | succ k ih =>
    rw [cZ_shift, show ((k : ℤ) + 1) - 1 = (k : ℤ) by ring, ih]
    congr 1; ring
  | pred k ih =>
    have h := cZ_shift (-(k : ℤ)) (r + (2 * (-(k : ℤ)) - 1))
    have h1 : r + (2 * -(k : ℤ) - 1) - (2 * -(k : ℤ) - 1) = r := by ring
    rw [h1] at h
    rw [← h, ih]
    congr 1; ring

/-! ### Part 6: Evaluating `PN` at `z = i`, `z = -1`, `z = q` to prove `psi = E2 ^ 3` -/

private noncomputable def evalQ {R : Type*} [CommRing R]
    (ev : ℤ → Rˣ) (hev0 : ev 0 = 1) (hev_add : ∀ a b, ev (a + b) = ev a * ev b) (s : ℤ) :
    R2 →+* AddMonoidAlgebra R ℤ where
  toFun p := p.coeff.sum fun mr c =>
    AddMonoidAlgebra.single (mr.2 + s * mr.1) ((c : R) * (ev mr.1 : R))
  map_zero' := by simp [AddMonoidAlgebra.coeff_zero]
  map_add' p q := by
    rw [AddMonoidAlgebra.coeff_add]
    refine Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => ?_)
    rw [Int.cast_add, add_mul, AddMonoidAlgebra.single_add]
  map_one' := by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp only [Int.cast_zero, zero_mul, AddMonoidAlgebra.single_zero])]
    simp only [Prod.fst_zero, Prod.snd_zero, hev0, Int.cast_one, Units.val_one, mul_one, mul_zero,
      add_zero, ← AddMonoidAlgebra.one_def]
  map_mul' p q := by
    have hsum : ∀ x : R2, x = x.coeff.sum fun mr c => AddMonoidAlgebra.single mr c := by
      intro x
      ext mr
      rw [Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single mr]
      · simp [AddMonoidAlgebra.coeff_single]
      · intro b _ hb; simp [AddMonoidAlgebra.coeff_single, hb]
      · intro hnot
        rw [Finsupp.mem_support_iff, not_not] at hnot
        simp [hnot]
    have hsingle : ∀ (mr₁ mr₂ : ℤ × ℤ) (c₁ c₂ : ℤ),
        (AddMonoidAlgebra.single mr₁ c₁ * AddMonoidAlgebra.single mr₂ c₂ : R2).coeff.sum
          (fun mr c => AddMonoidAlgebra.single (mr.2 + s * mr.1) ((c : R) * (ev mr.1 : R))) =
        AddMonoidAlgebra.single (mr₁.2 + s * mr₁.1) ((c₁ : R) * (ev mr₁.1 : R)) *
        AddMonoidAlgebra.single (mr₂.2 + s * mr₂.1) ((c₂ : R) * (ev mr₂.1 : R)) := by
      intro mr₁ mr₂ c₁ c₂
      rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (by simp), AddMonoidAlgebra.single_mul_single]
      simp only [Prod.fst_add, Prod.snd_add, hev_add, Units.val_mul, Int.cast_mul]
      congr 1 <;> ring
    have hadd_f : ∀ a b : R2,
        (a + b).coeff.sum (fun mr c => AddMonoidAlgebra.single (mr.2 + s * mr.1) ((c : R) * (ev mr.1 : R))) =
        a.coeff.sum (fun mr c => AddMonoidAlgebra.single (mr.2 + s * mr.1) ((c : R) * (ev mr.1 : R))) +
        b.coeff.sum (fun mr c => AddMonoidAlgebra.single (mr.2 + s * mr.1) ((c : R) * (ev mr.1 : R))) := by
      intro a b
      rw [AddMonoidAlgebra.coeff_add]
      exact Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by rw [Int.cast_add, add_mul, AddMonoidAlgebra.single_add])
    have hfin_sum : ∀ (t : Finset (ℤ × ℤ)) (f : (ℤ × ℤ) → R2),
        (∑ i ∈ t, f i).coeff.sum
          (fun mr c => AddMonoidAlgebra.single (mr.2 + s * mr.1) ((c : R) * (ev mr.1 : R))) =
        ∑ i ∈ t, (f i).coeff.sum
          (fun mr c => AddMonoidAlgebra.single (mr.2 + s * mr.1) ((c : R) * (ev mr.1 : R))) := by
      intro t f
      induction t using Finset.induction with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, AddMonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]
      | @insert a t ha ih => rw [Finset.sum_insert ha, hadd_f, ih, Finset.sum_insert ha]
    have hmul : p * q = ∑ a ∈ p.coeff.support, ∑ b ∈ q.coeff.support,
        AddMonoidAlgebra.single a (p.coeff a) * AddMonoidAlgebra.single b (q.coeff b) := by
      conv_lhs => rw [hsum p, hsum q]
      rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    rw [hmul, hfin_sum]
    simp_rw [hfin_sum, hsingle]
    rw [Finsupp.sum, Finsupp.sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]

private lemma evalQ_zm {R : Type*} [CommRing R]
    (ev : ℤ → Rˣ) (hev0 : ev 0 = 1) (hev_add : ∀ a b, ev (a + b) = ev a * ev b) (s m r : ℤ) :
    evalQ ev hev0 hev_add s (zm m r) = AddMonoidAlgebra.single (r + s * m) (ev m : R) := by
  change (AddMonoidAlgebra.single (m, r) (1 : ℤ)).coeff.sum
    (fun mr c => AddMonoidAlgebra.single (mr.2 + s * mr.1) ((c : R) * (ev mr.1 : R))) = _
  rw [AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp only [Int.cast_zero, zero_mul, AddMonoidAlgebra.single_zero])]
  simp only [Int.cast_one, one_mul]

private lemma evalQ_PN_apply {R : Type*} [CommRing R]
    (ev : ℤ → Rˣ) (hev0 : ev 0 = 1) (hev_add : ∀ a b, ev (a + b) = ev a * ev b)
    (s : ℤ) (N : ℕ) (r : ℤ) :
    (evalQ ev hev0 hev_add s (PN N)).coeff r =
      ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (((PN N).coeff (m, r - s * m) : ℤ) : R) * (ev m : R) := by
  change ((PN N).coeff.sum fun mr c =>
    AddMonoidAlgebra.single (mr.2 + s * mr.1) ((c : R) * (ev mr.1 : R))).coeff r = _
  rw [Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hsub : (PN N).coeff.support.filter (fun mr => mr.2 + s * mr.1 = r) ⊆
      (Finset.Icc (-(N : ℤ)) (N : ℤ)).image (fun m => (m, r - s * m)) := by
    intro mr hmr
    rw [Finset.mem_filter, Finsupp.mem_support_iff] at hmr
    have habs := (PN_support_bound N mr hmr.1).2
    rw [abs_le] at habs
    exact Finset.mem_image.mpr ⟨mr.1, Finset.mem_Icc.mpr habs, Prod.ext rfl (by linarith [hmr.2])⟩
  rw [← Finset.sum_filter_of_ne (p := fun mr => mr.2 + s * mr.1 = r)]
  · rw [Finset.sum_subset hsub]
    · rw [Finset.sum_image (by intro a _ b _ h; exact congr_arg Prod.fst h)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos (by ring)]
    · intro x hx hnot
      rw [Finset.mem_image] at hx
      obtain ⟨m, _, rfl⟩ := hx
      rw [Finset.mem_filter, Finsupp.mem_support_iff, not_and_or, not_not] at hnot
      rcases hnot with hz | hne
      · simp [hz]
      · exact absurd (by ring) hne
  · intro x _ hne
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
    by_contra h; exact hne (if_neg h)

private noncomputable def A_ser : PowerSeries ℤ := PowerSeries.mk fun n => cZ 0 n

private lemma A_ser_coeff_zero : PowerSeries.coeff 0 A_ser = 1 := by
  rw [A_ser, PowerSeries.coeff_mk, cZ]
  have : (PN 1).coeff (0, 0) = 1 := by
    rw [PN_step 0]
    have h0 : PN 0 = 1 := by simp [PN]
    rw [h0]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_zm_mul]
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
    simp only [Finsupp.single_apply, show (0 : ℤ × ℤ) = (0, 0) from rfl]
    decide
  exact this

private noncomputable def thetaNeg : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), if m ^ 2 = (n : ℤ) then (Int.negOnePow m : ℤ) else 0

private lemma thetaNeg_coeff_zero : PowerSeries.coeff 0 thetaNeg = 1 := by
  rw [thetaNeg, PowerSeries.coeff_mk]
  decide

private noncomputable def theta4Neg : PowerSeries ℤ := substPow 4 thetaNeg

private lemma theta4Neg_coeff_zero : PowerSeries.coeff 0 theta4Neg = 1 := by
  rw [theta4Neg, coeff_substPow, if_pos (dvd_zero 4), Nat.zero_div, thetaNeg_coeff_zero]

private def unitI : (Zsqrtd (-1))ˣ :=
  ⟨⟨0, 1⟩, ⟨0, -1⟩, by ext <;> norm_num, by ext <;> norm_num⟩

private def evI (m : ℤ) : (Zsqrtd (-1))ˣ := unitI ^ m

private lemma evI_zero : evI 0 = 1 := zpow_zero _
private lemma evI_add (a b : ℤ) : evI (a + b) = evI a * evI b := zpow_add _ a b

private lemma evI_add_neg_odd (k : ℤ) :
    (evI (2 * k + 1) : Zsqrtd (-1)) + (evI (-(2 * k + 1)) : Zsqrtd (-1)) = 0 := by
  unfold evI
  have hu2 : unitI ^ (2 : ℤ) = -1 := by
    apply Units.ext; change (⟨0, 1⟩ : Zsqrtd (-1)) ^ 2 = -1; rw [sq]; ext <;> norm_num
  have h1 : unitI ^ (2 * k + 1) = (-1) ^ k * unitI := by
    rw [zpow_add, zpow_mul, hu2, zpow_one]
  have h2 : unitI ^ (-(2 * k + 1)) = (-1) ^ (-k) * unitI⁻¹ := by
    rw [show -(2 * k + 1) = 2 * (-k) + (-1) by ring, zpow_add, zpow_mul, hu2, zpow_neg_one]
  have hneg : ((-1 : (Zsqrtd (-1))ˣ) ^ (-k)) = (-1 : (Zsqrtd (-1))ˣ) ^ k := by
    rw [zpow_neg, _root_.inv_eq_iff_mul_eq_one, ← zpow_add, ← two_mul, zpow_mul]
    norm_num
  rw [h1, h2, hneg, Units.val_mul, Units.val_mul, ← mul_add]
  have hu0 : (unitI : Zsqrtd (-1)) + ((unitI⁻¹ : (Zsqrtd (-1))ˣ) : Zsqrtd (-1)) = 0 := by
    ext <;> norm_num [unitI]
  rw [hu0, mul_zero]

private lemma evI_even (k : ℤ) :
    (evI (2 * k) : Zsqrtd (-1)) = ((Int.negOnePow k : ℤ) : Zsqrtd (-1)) := by
  unfold evI
  have hu2 : unitI ^ (2 : ℤ) = -1 := by
    apply Units.ext; change (⟨0, 1⟩ : Zsqrtd (-1)) ^ 2 = -1; rw [sq]; ext <;> norm_num
  rw [zpow_mul, hu2]
  rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h1 : (-1 : (Zsqrtd (-1))ˣ) ^ (t + t) = 1 := by
      rw [← two_mul, zpow_mul]; norm_num
    have h2 : Int.negOnePow (t + t) = 1 := by
      rw [Int.negOnePow_def, ← two_mul, zpow_mul]; norm_num
    rw [h1, h2]; simp
  · have h1 : (-1 : (Zsqrtd (-1))ˣ) ^ (2 * t + 1) = -1 := by
      rw [zpow_add, zpow_mul]; norm_num
    have h2 : Int.negOnePow (2 * t + 1) = -1 := by
      rw [Int.negOnePow_def, zpow_add, zpow_mul]; norm_num
    rw [h1, h2]; simp

private lemma coeff_prod_one_add_4k2 (n N : ℕ) (hN : n < N) :
    PowerSeries.coeff n (∏ k ∈ Finset.range N, ((1 : PowerSeries ℤ) + X ^ (4 * k + 2))) =
      PowerSeries.coeff n (A_ser * theta4Neg) := by
  have hev_prod :
      evalQ evI evI_zero evI_add 0 (PN N) =
        ∏ k ∈ Finset.range N, (1 + AddMonoidAlgebra.single (4 * (k : ℤ) + 2) (1 : Zsqrtd (-1))) := by
    rw [PN, map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_mul, map_add, map_add, map_one, evalQ_zm, evalQ_zm]
    simp only [zero_mul, add_zero]
    have hsum : AddMonoidAlgebra.single (2 * (k : ℤ) + 1) (evI 1 : Zsqrtd (-1)) +
        AddMonoidAlgebra.single (2 * (k : ℤ) + 1) (evI (-1) : Zsqrtd (-1)) = 0 := by
      rw [← AddMonoidAlgebra.single_add]
      have : (evI 1 : Zsqrtd (-1)) + (evI (-1) : Zsqrtd (-1)) = 0 := by
        simpa using evI_add_neg_odd 0
      rw [this, AddMonoidAlgebra.single_zero]
    have hmul : AddMonoidAlgebra.single (2 * (k : ℤ) + 1) (evI 1 : Zsqrtd (-1)) *
        AddMonoidAlgebra.single (2 * (k : ℤ) + 1) (evI (-1) : Zsqrtd (-1)) =
        AddMonoidAlgebra.single (4 * (k : ℤ) + 2) (1 : Zsqrtd (-1)) := by
      rw [AddMonoidAlgebra.single_mul_single]
      have h1 : (evI 1 : Zsqrtd (-1)) * (evI (-1) : Zsqrtd (-1)) = 1 := by
        rw [← Units.val_mul, ← evI_add]; simp [evI_zero]
      rw [h1]; congr 1; ring
    linear_combination hsum + hmul
  have hnn : ∀ M' : ℕ, ∀ z : ℤ, z < 0 →
      (∏ k ∈ Finset.range M', (1 + AddMonoidAlgebra.single (4 * (k : ℤ) + 2) (1 : Zsqrtd (-1)))).coeff z = 0 := by
    intro M'
    induction M' with
    | zero =>
      intro z hz; simp only [Finset.prod_range_zero, AddMonoidAlgebra.one_def,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (by omega : (0 : ℤ) ≠ z)]
    | succ M' ih' =>
      intro z hz
      rw [Finset.prod_range_succ, mul_add, mul_one, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        ih' z hz, zero_add, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, ih' _ (by omega)]
  have hcast_prod : ∀ M : ℕ, ∀ r : ℕ,
      (∏ k ∈ Finset.range M, (1 + AddMonoidAlgebra.single (4 * (k : ℤ) + 2) (1 : Zsqrtd (-1)))).coeff (r : ℤ) =
        ((PowerSeries.coeff r (∏ k ∈ Finset.range M, ((1 : PowerSeries ℤ) + X ^ (4 * k + 2))) : ℤ) :
          Zsqrtd (-1)) := by
    intro M
    induction M with
    | zero =>
      intro r
      simp only [Finset.prod_range_zero, PowerSeries.coeff_one, AddMonoidAlgebra.one_def,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hr : r = 0
      · subst hr; simp
      · rw [if_neg (by omega), if_neg hr]; simp
    | succ M ih =>
      intro r
      rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_add, mul_one, mul_add, mul_one,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, Int.cast_add, ih r,
        PowerSeries.coeff_mul_X_pow', AddMonoidAlgebra.coeff_mul_single_apply, mul_one,
        ← sub_eq_add_neg]
      congr 1
      by_cases hle : 4 * M + 2 ≤ r
      · rw [if_pos hle, show (r : ℤ) - (4 * (M : ℤ) + 2) = ((r - (4 * M + 2) : ℕ) : ℤ) by omega, ih]
      · rw [if_neg hle, Int.cast_zero]; exact hnn M _ (by omega)
  have hval := evalQ_PN_apply evI evI_zero evI_add 0 N (n : ℤ)
  rw [hev_prod, hcast_prod N n] at hval
  simp only [zero_mul, sub_zero] at hval
  have hrhs :
      (∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (((PN N).coeff (m, (n : ℤ)) : ℤ) : Zsqrtd (-1)) * (evI m : Zsqrtd (-1))) =
      ((PowerSeries.coeff n (A_ser * theta4Neg) : ℤ) : Zsqrtd (-1)) := by
    have hterm : ∀ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (((PN N).coeff (m, (n : ℤ)) : ℤ) : Zsqrtd (-1)) * (evI m : Zsqrtd (-1)) =
          ((cZ 0 ((n : ℤ) - m ^ 2) : ℤ) : Zsqrtd (-1)) * (evI m : Zsqrtd (-1)) := by
      intro m _
      rw [PN_eq_cZ N m (n : ℤ) (by omega), cZ_eq_cZ0]
    rw [Finset.sum_congr rfl hterm]
    let I := Finset.Icc (-(N : ℤ)) (N : ℤ)
    rw [← Finset.sum_filter_add_sum_filter_not I (fun m : ℤ => Even m)]
    have hodd_zero :
        (∑ m ∈ I.filter (fun m : ℤ => ¬ Even m),
          ((cZ 0 ((n : ℤ) - m ^ 2) : ℤ) : Zsqrtd (-1)) * (evI m : Zsqrtd (-1))) = 0 := by
      have hneg_eq :
          (∑ m ∈ I.filter (fun m : ℤ => ¬ Even m),
            ((cZ 0 ((n : ℤ) - m ^ 2) : ℤ) : Zsqrtd (-1)) * (evI m : Zsqrtd (-1))) =
          ∑ m ∈ I.filter (fun m : ℤ => ¬ Even m),
            ((cZ 0 ((n : ℤ) - m ^ 2) : ℤ) : Zsqrtd (-1)) * (evI (-m) : Zsqrtd (-1)) := by
        refine Finset.sum_bij (fun m _ => -m) ?_ ?_ ?_ ?_
        · intro m hm
          simp only [I, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
          exact ⟨⟨by omega, by omega⟩, by simpa [even_neg] using hm.2⟩
        · intro a _ b _ h; omega
        · intro m hm
          simp only [I, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
          exact ⟨-m, ⟨⟨by omega, by omega⟩, by simpa [even_neg] using hm.2⟩, neg_neg m⟩
        · intro m _; rw [neg_sq, neg_neg]
      have htwice : (2 : Zsqrtd (-1)) *
          (∑ m ∈ I.filter (fun m : ℤ => ¬ Even m),
            ((cZ 0 ((n : ℤ) - m ^ 2) : ℤ) : Zsqrtd (-1)) * (evI m : Zsqrtd (-1))) = 0 := by
        rw [two_mul]
        conv_lhs => rhs; rw [hneg_eq]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [← mul_add]
        simp only [Finset.mem_filter] at hm
        have hodd_m : Odd m := Int.not_even_iff_odd.mp hm.2
        obtain ⟨k, rfl⟩ := hodd_m
        rw [evI_add_neg_odd k, mul_zero]
      have h2ne : (2 : Zsqrtd (-1)) ≠ 0 := by intro h; have := congr_arg Zsqrtd.re h; norm_num at this
      exact (mul_eq_zero.mp htwice).resolve_left h2ne
    rw [hodd_zero, add_zero]
    rw [PowerSeries.coeff_mul, Int.cast_sum]
    have heven_bij :
        (∑ m ∈ I.filter (fun m : ℤ => Even m),
          ((cZ 0 ((n : ℤ) - m ^ 2) : ℤ) : Zsqrtd (-1)) * (evI m : Zsqrtd (-1))) =
        ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          ((cZ 0 ((n : ℤ) - 4 * k ^ 2) : ℤ) : Zsqrtd (-1)) * ((Int.negOnePow k : ℤ) : Zsqrtd (-1)) := by
      rw [← Finset.sum_filter_of_ne (p := fun m => m ^ 2 ≤ (n : ℤ))]
      · symm
        rw [← Finset.sum_filter_of_ne (p := fun k => 4 * k ^ 2 ≤ (n : ℤ))]
        · refine Finset.sum_bij (fun k _ => 2 * k) ?_ ?_ ?_ ?_
          · intro k hk
            simp only [I, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
            refine ⟨⟨⟨?_, ?_⟩, ⟨k, by ring⟩⟩, by nlinarith⟩ <;> nlinarith
          · intro a _ b _ h; omega
          · intro m hm
            simp only [I, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
            obtain ⟨k, rfl⟩ := hm.1.2
            refine ⟨k, ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith⟩, by ring⟩
          · intro k _
            rw [evI_even k, show (2 * k) ^ 2 = 4 * k ^ 2 by ring]
        · intro k _ hne; by_contra hlt
          rw [cZ_zero_of_lt_sq 0 _ (by omega)] at hne; simp at hne
      · intro m _ hne; by_contra hlt
        rw [cZ_zero_of_lt_sq 0 _ (by omega)] at hne; simp at hne
    rw [heven_bij]
    have hsum_anti :
        (∑ x ∈ HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff x.1 A_ser * PowerSeries.coeff x.2 theta4Neg) =
        ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), cZ 0 ((n : ℤ) - 4 * k ^ 2) * (Int.negOnePow k : ℤ) := by
      have h1 : ∀ x ∈ HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff x.1 A_ser * PowerSeries.coeff x.2 theta4Neg =
          ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            if 4 * k ^ 2 = (x.2 : ℤ) then cZ 0 x.1 * (Int.negOnePow k : ℤ) else 0 := by
        intro x hx
        have hsum : x.1 + x.2 = n := by simpa using hx
        rw [A_ser, PowerSeries.coeff_mk, theta4Neg, coeff_substPow]
        by_cases h4 : 4 ∣ x.2
        · rw [if_pos h4, thetaNeg, PowerSeries.coeff_mk, Finset.mul_sum]
          have hsub : (Finset.Icc (-((x.2 / 4 : ℕ) : ℤ)) ((x.2 / 4 : ℕ) : ℤ)) ⊆
              Finset.Icc (-(n : ℤ)) (n : ℤ) := by
            intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
          rw [Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun k _ => ?_
            have hiff : k ^ 2 = ((x.2 / 4 : ℕ) : ℤ) ↔ 4 * k ^ 2 = (x.2 : ℤ) := by
              obtain ⟨q, hq⟩ := h4
              rw [hq, Nat.mul_div_cancel_left q (by omega)]
              push_cast; constructor <;> intro h <;> linarith
            by_cases hk : k ^ 2 = ((x.2 / 4 : ℕ) : ℤ)
            · rw [if_pos hk, if_pos (hiff.mp hk)]
            · rw [if_neg hk, if_neg (fun h => hk (hiff.mpr h)), mul_zero]
          · intro k _ hnot
            rw [Finset.mem_Icc] at hnot
            have hne : k ^ 2 ≠ ((x.2 / 4 : ℕ) : ℤ) := by
              intro hsq; apply hnot; have : k ^ 2 ≤ ((x.2 / 4 : ℕ) : ℤ) := by omega
              constructor <;> nlinarith
            rw [if_neg hne, mul_zero]
        · rw [if_neg h4, mul_zero]
          symm
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [if_neg]
          intro hsq
          exact h4 ⟨k.natAbs ^ 2, by
            have : (k ^ 2 : ℤ) = ((k.natAbs ^ 2 : ℕ) : ℤ) := by simp
            omega⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hle : 4 * k ^ 2 ≤ (n : ℤ)
      · set b : ℕ := 4 * k.natAbs ^ 2
        have hb : (b : ℤ) = 4 * k ^ 2 := by push_cast [b]; simp
        have hbn : b ≤ n := by omega
        rw [Finset.sum_eq_single (n - b, b)]
        · rw [if_pos hb.symm]
          congr 2; omega
        · intro x hx hne
          have hsum : x.1 + x.2 = n := by simpa using hx
          rw [if_neg]
          intro hsq
          apply hne; ext <;> dsimp only <;> omega
        · intro hnot
          exfalso; exact hnot (by simpa using (by omega : n - b + b = n))
      · rw [cZ_zero_of_lt_sq 0 _ (by omega), zero_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hsum : x.1 + x.2 = n := by simpa using hx
        rw [if_neg]; omega
    rw [← Int.cast_sum, hsum_anti, Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => by push_cast; rfl
  rw [hrhs] at hval
  have hre := congr_arg Zsqrtd.re hval
  simpa using hre

private lemma coeff_prod_one_sub_2k1_sq (n N : ℕ) (hN : n < N) :
    PowerSeries.coeff n (∏ k ∈ Finset.range N, ((1 : PowerSeries ℤ) - X ^ (2 * k + 1)) ^ 2) =
      PowerSeries.coeff n (A_ser * thetaNeg) := by
  have hev_prod :
      evalQ Int.negOnePow Int.negOnePow_zero Int.negOnePow_add 0 (PN N) =
        ∏ k ∈ Finset.range N, (1 - AddMonoidAlgebra.single (2 * (k : ℤ) + 1) (1 : ℤ)) ^ 2 := by
    rw [PN, map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_mul, map_add, map_add, map_one, evalQ_zm, evalQ_zm]
    simp only [zero_mul, add_zero]
    have h1 : (Int.negOnePow 1 : ℤ) = -1 := by decide
    have h2 : (Int.negOnePow (-1) : ℤ) = -1 := by decide
    rw [h1, h2, AddMonoidAlgebra.single_neg, ← sub_eq_add_neg, sq]
  have hnn : ∀ M' : ℕ, ∀ z : ℤ, z < 0 →
      (∏ k ∈ Finset.range M', (1 - AddMonoidAlgebra.single (2 * (k : ℤ) + 1) (1 : ℤ)) ^ 2).coeff z = 0 := by
    intro M'
    induction M' with
    | zero =>
      intro z hz; simp only [Finset.prod_range_zero, AddMonoidAlgebra.one_def,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (by omega : (0 : ℤ) ≠ z)]
    | succ M' ih' =>
      intro z hz
      rw [Finset.prod_range_succ]
      set P := ∏ k ∈ Finset.range M', (1 - AddMonoidAlgebra.single (2 * (k : ℤ) + 1) (1 : ℤ)) ^ 2
      set s := AddMonoidAlgebra.single (2 * (M' : ℤ) + 1) (1 : ℤ)
      have hstep : ∀ p : AddMonoidAlgebra ℤ ℤ, (∀ w < 0, p.coeff w = 0) →
          ∀ w < 0, (p - p * s).coeff w = 0 := by
        intro p hp w hw
        rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hp w hw, zero_sub, neg_eq_zero,
          AddMonoidAlgebra.coeff_mul_single_apply, mul_one, hp _ (by omega)]
      rw [show P * (1 - s) ^ 2 = (P - P * s) - (P - P * s) * s by ring]
      exact hstep (P - P * s) (hstep P ih') z hz
  have hcast_prod : ∀ M : ℕ, ∀ r : ℕ,
      (∏ k ∈ Finset.range M, (1 - AddMonoidAlgebra.single (2 * (k : ℤ) + 1) (1 : ℤ)) ^ 2).coeff (r : ℤ) =
        PowerSeries.coeff r (∏ k ∈ Finset.range M, ((1 : PowerSeries ℤ) - X ^ (2 * k + 1)) ^ 2) := by
    intro M
    induction M with
    | zero =>
      intro r; simp only [Finset.prod_range_zero, PowerSeries.coeff_one, AddMonoidAlgebra.one_def,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hr : r = 0
      · subst hr; simp
      · rw [if_neg (by omega), if_neg hr]
    | succ M ih =>
      intro r
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      set P := ∏ k ∈ Finset.range M, (1 - AddMonoidAlgebra.single (2 * (k : ℤ) + 1) (1 : ℤ)) ^ 2
      set Q := ∏ k ∈ Finset.range M, ((1 : PowerSeries ℤ) - X ^ (2 * k + 1)) ^ 2
      set s := AddMonoidAlgebra.single (2 * (M : ℤ) + 1) (1 : ℤ)
      set t : PowerSeries ℤ := X ^ (2 * M + 1)
      have h1 : P * (1 - s) ^ 2 = P - 2 • (P * s) + (P * s) * s := by rw [sq, two_smul]; ring
      have h2 : Q * (1 - t) ^ 2 = Q - 2 • (Q * t) + (Q * t) * t := by rw [sq, two_smul]; ring
      rw [h1, h2]
      simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul,
        Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, map_add, map_sub, map_nsmul, ih r]
      have hPs1 : (P * s).coeff (r : ℤ) = P.coeff ((r : ℤ) - (2 * (M : ℤ) + 1)) := by
        dsimp only [s]; rw [AddMonoidAlgebra.coeff_mul_single_apply, mul_one, ← sub_eq_add_neg]
      have hPs2 : ((P * s) * s).coeff (r : ℤ) = P.coeff ((r : ℤ) - (2 * (M : ℤ) + 1) - (2 * (M : ℤ) + 1)) := by
        dsimp only [s]; rw [AddMonoidAlgebra.coeff_mul_single_apply, mul_one, ← sub_eq_add_neg,
          AddMonoidAlgebra.coeff_mul_single_apply, mul_one, ← sub_eq_add_neg]
      rw [hPs1, hPs2]
      have hP1 : P.coeff ((r : ℤ) - (2 * (M : ℤ) + 1)) = PowerSeries.coeff r (Q * t) := by
        rw [PowerSeries.coeff_mul_X_pow']
        by_cases hle : 2 * M + 1 ≤ r
        · rw [if_pos hle, show (r : ℤ) - (2 * (M : ℤ) + 1) = ((r - (2 * M + 1) : ℕ) : ℤ) by omega, ih]
        · rw [if_neg hle]; exact hnn M _ (by omega)
      have hP2 : P.coeff ((r : ℤ) - (2 * (M : ℤ) + 1) - (2 * (M : ℤ) + 1)) =
          PowerSeries.coeff r (Q * t * t) := by
        rw [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow']
        by_cases hle1 : 2 * M + 1 ≤ r
        · rw [if_pos hle1]
          by_cases hle2 : 2 * M + 1 ≤ r - (2 * M + 1)
          · rw [if_pos hle2, show (r : ℤ) - (2 * (M : ℤ) + 1) - (2 * (M : ℤ) + 1) =
              ((r - (2 * M + 1) - (2 * M + 1) : ℕ) : ℤ) by omega, ih]
          · rw [if_neg hle2]; exact hnn M _ (by omega)
        · rw [if_neg hle1]; exact hnn M _ (by omega)
      rw [hP1, hP2]
  have hval := evalQ_PN_apply Int.negOnePow Int.negOnePow_zero Int.negOnePow_add 0 N (n : ℤ)
  rw [hev_prod, hcast_prod N n] at hval
  simp only [zero_mul, sub_zero, Int.cast_id] at hval
  rw [hval, PowerSeries.coeff_mul]
  have h1 : ∀ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (PN N).coeff (m, (n : ℤ)) * (Int.negOnePow m : ℤ) = cZ 0 ((n : ℤ) - m ^ 2) * (Int.negOnePow m : ℤ) := by
    intro m _
    rw [PN_eq_cZ N m (n : ℤ) (by omega), cZ_eq_cZ0]
  rw [Finset.sum_congr rfl h1]
  have hsub : Finset.Icc (-(n : ℤ)) (n : ℤ) ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
  rw [← Finset.sum_subset hsub]
  · symm
    have h2 : ∀ x ∈ HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff x.1 A_ser * PowerSeries.coeff x.2 thetaNeg =
        ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          if m ^ 2 = (x.2 : ℤ) then cZ 0 x.1 * (Int.negOnePow m : ℤ) else 0 := by
      intro x hx
      have hsum : x.1 + x.2 = n := by simpa using hx
      rw [A_ser, PowerSeries.coeff_mk, thetaNeg, PowerSeries.coeff_mk, Finset.mul_sum]
      have hsubx : Finset.Icc (-(x.2 : ℤ)) (x.2 : ℤ) ⊆ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
        intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
      rw [Finset.sum_subset hsubx]
      · refine Finset.sum_congr rfl fun m _ => ?_; split_ifs <;> simp
      · intro m _ hnot
        rw [Finset.mem_Icc] at hnot
        have hne : m ^ 2 ≠ (x.2 : ℤ) := by
          intro hsq; apply hnot; constructor <;> nlinarith
        rw [if_neg hne, mul_zero]
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hle : m ^ 2 ≤ (n : ℤ)
    · set b : ℕ := m.natAbs ^ 2
      have hb : (b : ℤ) = m ^ 2 := by push_cast [b]; simp
      have hbn : b ≤ n := by omega
      rw [Finset.sum_eq_single (n - b, b)]
      · rw [if_pos hb.symm]; congr 2; omega
      · intro x hx hne
        have hsum : x.1 + x.2 = n := by simpa using hx
        rw [if_neg]; intro hsq; apply hne; ext <;> dsimp only <;> omega
      · intro hnot; exfalso; exact hnot (by simpa using (by omega : n - b + b = n))
    · rw [cZ_zero_of_lt_sq 0 _ (by omega), zero_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hsum : x.1 + x.2 = n := by simpa using hx
      rw [if_neg]; omega
  · intro m _ hnot
    rw [Finset.mem_Icc] at hnot
    have hlt : (n : ℤ) - m ^ 2 < 0 ^ 2 := by
      rcases lt_or_ge m (-(n : ℤ)) with h | h
      · nlinarith
      · have : (n : ℤ) < m := by omega
        nlinarith
    rw [cZ_zero_of_lt_sq 0 _ hlt, zero_mul]

private lemma A_ser_mul_pentagonal_two :
    A_ser * substPow 2 (PowerSeries.pentagonalSeries ℤ) = 1 := by
  let E := PowerSeries.pentagonalSeries ℤ
  let B := A_ser * substPow 2 E
  have hB4 : substPow 4 B = B := by
    have hmul_eq : substPow 4 B * theta4Neg = B * theta4Neg := by
      ext n
      have hE : ∀ᶠ s : Finset ℕ in Filter.atTop,
          ∀ d ≤ n, PowerSeries.coeff d (∏ i ∈ s, ((1 : PowerSeries ℤ) - X ^ (i + 1))) =
            PowerSeries.coeff d E := by
        have hall : ∀ d ∈ Finset.range (n + 1), ∀ᶠ s : Finset ℕ in Filter.atTop,
            PowerSeries.coeff d (∏ i ∈ s, ((1 : PowerSeries ℤ) - X ^ (i + 1))) =
              PowerSeries.coeff d E :=
          fun d _ => PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ d
        filter_upwards [(Finset.eventually_all (Finset.range (n + 1))).mpr hall] with s hs d hd
        exact hs d (Finset.mem_range.mpr (by omega))
      obtain ⟨s0, hs0⟩ := Filter.eventually_atTop.mp hE
      let M : ℕ := max (n + 1) (s0.sup id + 1)
      have hsM : ∀ K ≥ M, ∀ d ≤ n,
          PowerSeries.coeff d (∏ i ∈ Finset.range K, ((1 : PowerSeries ℤ) - X ^ (i + 1))) =
            PowerSeries.coeff d E := by
        intro K hK
        refine hs0 (Finset.range K) fun i hi => ?_
        have hle : i ≤ s0.sup id := Finset.le_sup (f := id) hi
        exact Finset.mem_range.mpr (by omega)
      have hsplit_2 : ∀ K : ℕ,
          (∏ i ∈ Finset.range (2 * K), ((1 : PowerSeries ℤ) - X ^ (2 * (i + 1)))) =
            (∏ t ∈ Finset.range K, ((1 : PowerSeries ℤ) - X ^ (4 * (t + 1)))) *
            (∏ t ∈ Finset.range K, ((1 : PowerSeries ℤ) - X ^ (4 * t + 2))) := by
        intro K
        induction K with
        | zero => simp
        | succ K ih =>
          rw [show 2 * (K + 1) = 2 * K + 1 + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
            ih, Finset.prod_range_succ, Finset.prod_range_succ]
          have e1 : 2 * (2 * K + 1) = 4 * K + 2 := by omega
          have e2 : 2 * (2 * K + 1 + 1) = 4 * (K + 1) := by omega
          rw [e1, e2]; ring
      have hsplit_4 : ∀ K : ℕ,
          (∏ t ∈ Finset.range (2 * K), ((1 : PowerSeries ℤ) - X ^ (4 * (t + 1)))) =
            (∏ u ∈ Finset.range K, ((1 : PowerSeries ℤ) - X ^ (8 * (u + 1)))) *
            (∏ u ∈ Finset.range K, ((1 : PowerSeries ℤ) - X ^ (8 * u + 4))) := by
        intro K
        induction K with
        | zero => simp
        | succ K ih =>
          rw [show 2 * (K + 1) = 2 * K + 1 + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
            ih, Finset.prod_range_succ, Finset.prod_range_succ]
          have e1 : 4 * (2 * K + 1) = 8 * K + 4 := by omega
          have e2 : 4 * (2 * K + 1 + 1) = 8 * (K + 1) := by omega
          rw [e1, e2]; ring
      have hdiff_sq : ∀ K : ℕ,
          (∏ t ∈ Finset.range K, ((1 : PowerSeries ℤ) - X ^ (4 * t + 2))) *
          (∏ t ∈ Finset.range K, ((1 : PowerSeries ℤ) + X ^ (4 * t + 2))) =
            ∏ t ∈ Finset.range K, ((1 : PowerSeries ℤ) - X ^ (8 * t + 4)) := by
        intro K
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ => ?_
        have : (X : PowerSeries ℤ) ^ (4 * t + 2) * X ^ (4 * t + 2) = X ^ (8 * t + 4) := by
          rw [← pow_add]; congr 1; omega
        linear_combination -this
      have htail : ∀ d ≤ n,
          PowerSeries.coeff d (∏ t ∈ Finset.Ico M (2 * M), ((1 : PowerSeries ℤ) - X ^ (8 * t + 4))) =
            if d = 0 then 1 else 0 := by
        have hgen : ∀ (s : Finset ℕ), (∀ t ∈ s, n < 8 * t + 4) → ∀ d ≤ n,
            PowerSeries.coeff d (∏ t ∈ s, ((1 : PowerSeries ℤ) - X ^ (8 * t + 4))) =
              if d = 0 then 1 else 0 := by
          intro s
          induction s using Finset.induction with
          | empty => intro _ d _; simp [PowerSeries.coeff_one]
          | @insert a s ha ih =>
            intro hgt d hd
            rw [Finset.prod_insert ha, sub_mul, one_mul, map_sub, mul_comm (X ^ (8 * a + 4)),
              PowerSeries.coeff_mul_X_pow', if_neg (by have := hgt a (Finset.mem_insert_self a s); omega),
              sub_zero]
            exact ih (fun t ht => hgt t (Finset.mem_insert_of_mem ht)) d hd
        exact hgen _ (fun t ht => by have := (Finset.mem_Ico.mp ht).1; omega)
      have hprod_id :
          (∏ i ∈ Finset.range (4 * M), ((1 : PowerSeries ℤ) - X ^ (2 * (i + 1)))) *
          (∏ t ∈ Finset.range (2 * M), ((1 : PowerSeries ℤ) + X ^ (4 * t + 2))) =
          ((∏ u ∈ Finset.range M, ((1 : PowerSeries ℤ) - X ^ (8 * (u + 1)))) *
           (∏ u ∈ Finset.range M, ((1 : PowerSeries ℤ) - X ^ (8 * u + 4)) ^ 2)) *
          (∏ t ∈ Finset.Ico M (2 * M), ((1 : PowerSeries ℤ) - X ^ (8 * t + 4))) := by
        rw [show 4 * M = 2 * (2 * M) by omega, hsplit_2 (2 * M), mul_assoc, hdiff_sq (2 * M),
          hsplit_4 M]
        have hIco : (∏ t ∈ Finset.range (2 * M), ((1 : PowerSeries ℤ) - X ^ (8 * t + 4))) =
            (∏ u ∈ Finset.range M, ((1 : PowerSeries ℤ) - X ^ (8 * u + 4))) *
            (∏ t ∈ Finset.Ico M (2 * M), ((1 : PowerSeries ℤ) - X ^ (8 * t + 4))) := by
          rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x h1 h2 => by
            rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)]
          congr 1; ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        rw [hIco, Finset.prod_pow]; ring
      have hc := congr_arg (PowerSeries.coeff n) hprod_id
      have hLHS :
          PowerSeries.coeff n ((∏ i ∈ Finset.range (4 * M), ((1 : PowerSeries ℤ) - X ^ (2 * (i + 1)))) *
            (∏ t ∈ Finset.range (2 * M), ((1 : PowerSeries ℤ) + X ^ (4 * t + 2)))) =
          PowerSeries.coeff n (B * theta4Neg) := by
        have hB_eq : B * theta4Neg = substPow 2 E * (A_ser * theta4Neg) := by dsimp [B]; ring
        rw [hB_eq, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hsum : x.1 + x.2 = n := by simpa using hx
        have hL1 : PowerSeries.coeff x.1 (∏ i ∈ Finset.range (4 * M), ((1 : PowerSeries ℤ) - X ^ (2 * (i + 1)))) =
            PowerSeries.coeff x.1 (substPow 2 E) := by
          have hsub2 : (∏ i ∈ Finset.range (4 * M), ((1 : PowerSeries ℤ) - X ^ (2 * (i + 1)))) =
              substPow 2 (∏ i ∈ Finset.range (4 * M), ((1 : PowerSeries ℤ) - X ^ (i + 1))) := by
            rw [substPow_prod 2 (by omega)]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [substPow_sub, substPow_one 2 (by omega), substPow_X_pow 2 (i + 1) (by omega)]
          rw [hsub2, coeff_substPow, coeff_substPow]
          split_ifs with h2
          · exact hsM (4 * M) (by omega) (x.1 / 2) (by omega)
          · rfl
        have hL2 := coeff_prod_one_add_4k2 x.2 (2 * M) (by omega)
        rw [hL1, hL2]
      have hRHS :
          PowerSeries.coeff n (((∏ u ∈ Finset.range M, ((1 : PowerSeries ℤ) - X ^ (8 * (u + 1)))) *
            (∏ u ∈ Finset.range M, ((1 : PowerSeries ℤ) - X ^ (8 * u + 4)) ^ 2)) *
            (∏ t ∈ Finset.Ico M (2 * M), ((1 : PowerSeries ℤ) - X ^ (8 * t + 4)))) =
          PowerSeries.coeff n (substPow 4 B * theta4Neg) := by
        rw [PowerSeries.coeff_mul, Finset.sum_eq_single (n, 0)]
        · rw [htail 0 (Nat.zero_le n), if_pos rfl, mul_one]
          have hB4_eq : substPow 4 B * theta4Neg =
              substPow 8 E * substPow 4 (A_ser * thetaNeg) := by
            dsimp [B, theta4Neg]
            rw [substPow_mul 4 (by omega), substPow_mul 4 (by omega),
              substPow_substPow 4 2 (by omega) (by omega)]
            ring
          rw [hB4_eq, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hsum : x.1 + x.2 = n := by simpa using hx
          have hR1 : PowerSeries.coeff x.1 (∏ u ∈ Finset.range M, ((1 : PowerSeries ℤ) - X ^ (8 * (u + 1)))) =
              PowerSeries.coeff x.1 (substPow 8 E) := by
            have hsub8 : (∏ u ∈ Finset.range M, ((1 : PowerSeries ℤ) - X ^ (8 * (u + 1)))) =
                substPow 8 (∏ u ∈ Finset.range M, ((1 : PowerSeries ℤ) - X ^ (u + 1))) := by
              rw [substPow_prod 8 (by omega)]
              refine Finset.prod_congr rfl fun u _ => ?_
              rw [substPow_sub, substPow_one 8 (by omega), substPow_X_pow 8 (u + 1) (by omega)]
            rw [hsub8, coeff_substPow, coeff_substPow]
            split_ifs with h8
            · exact hsM M (le_refl _) (x.1 / 8) (by omega)
            · rfl
          have hR2 : PowerSeries.coeff x.2 (∏ u ∈ Finset.range M, ((1 : PowerSeries ℤ) - X ^ (8 * u + 4)) ^ 2) =
              PowerSeries.coeff x.2 (substPow 4 (A_ser * thetaNeg)) := by
            have hsub4 : (∏ u ∈ Finset.range M, ((1 : PowerSeries ℤ) - X ^ (8 * u + 4)) ^ 2) =
                substPow 4 (∏ u ∈ Finset.range M, ((1 : PowerSeries ℤ) - X ^ (2 * u + 1)) ^ 2) := by
              rw [substPow_prod 4 (by omega)]
              refine Finset.prod_congr rfl fun u _ => ?_
              rw [sq, sq, substPow_mul 4 (by omega), substPow_sub, substPow_one 4 (by omega),
                substPow_X_pow 4 (2 * u + 1) (by omega), show 4 * (2 * u + 1) = 8 * u + 4 by omega]
            rw [hsub4, coeff_substPow, coeff_substPow]
            split_ifs with h4
            · exact coeff_prod_one_sub_2k1_sq (x.2 / 4) M (by omega)
            · rfl
          rw [hR1, hR2]
        · intro x hx hne
          have hsum : x.1 + x.2 = n := by simpa using hx
          have hx2 : x.2 ≠ 0 := by intro h0; apply hne; ext <;> dsimp only <;> omega
          rw [htail x.2 (by omega), if_neg hx2, mul_zero]
        · intro hnot; exfalso; exact hnot (by simp)
      rw [hLHS, hRHS] at hc
      exact hc.symm
    have hunit : IsUnit theta4Neg := by
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
        theta4Neg_coeff_zero]
      exact isUnit_one
    exact hunit.mul_right_cancel hmul_eq
  have hB0 : PowerSeries.coeff 0 B = 1 := by
    rw [show B = A_ser * substPow 2 E from rfl, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
      A_ser_coeff_zero, coeff_substPow, if_pos (dvd_zero 2), Nat.zero_div]
    have hE0 : PowerSeries.coeff 0 E = 1 := by
      have : (0 : ℕ) = pentagonal 0 := by decide
      rw [this, PowerSeries.coeff_pentagonalSeries_pentagonal]; simp
    rw [hE0, mul_one]
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [hB0, PowerSeries.coeff_one, if_pos rfl]
    | succ m =>
      rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m)]
      have hc := congr_arg (PowerSeries.coeff (m + 1)) hB4
      rw [coeff_substPow] at hc
      rw [← hc]
      split_ifs with h4
      · have hlt : (m + 1) / 4 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by omega)
        have hpos : (m + 1) / 4 ≠ 0 := by
          obtain ⟨q, hq⟩ := h4
          have : q ≠ 0 := by rintro rfl; omega
          rw [hq, Nat.mul_div_cancel_left q (by omega)]; exact this
        rw [ih _ hlt, PowerSeries.coeff_one, if_neg hpos]
      · rfl

private lemma psi_eq_pentagonal_cube : psi = (PowerSeries.pentagonalSeries (ZMod 2)) ^ 3 := by
  let ev1 : ℤ → ℤˣ := fun _ => 1
  have hev1_0 : ev1 0 = 1 := rfl
  have hev1_add : ∀ a b, ev1 (a + b) = ev1 a * ev1 b := fun _ _ => (mul_one 1).symm
  let psiZ : PowerSeries ℤ :=
    PowerSeries.mk fun n => if ∃ j : ℕ, tri j = n then 1 else 0
  have hcoeff_psiZ : ∀ n : ℕ,
      PowerSeries.coeff n psiZ = if ∃ j : ℕ, tri j = n then 1 else 0 :=
    fun n => PowerSeries.coeff_mk n _
  have heval_q : ∀ (n N : ℕ), 2 * n + 2 < N →
      PowerSeries.coeff (2 * n)
        (∏ k ∈ Finset.range (N - 1), ((1 : PowerSeries ℤ) + X ^ (2 * (k + 1))) ^ 2) =
      PowerSeries.coeff (2 * n) (A_ser * substPow 2 psiZ) := by
    intro n N hN
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have hM : 2 * n + 1 < M := by omega
    have hprod_eval :
        evalQ ev1 hev1_0 hev1_add 1 (PN (M + 1)) =
          2 • ((1 + AddMonoidAlgebra.single (2 * (M : ℤ) + 2) (1 : ℤ)) *
            ∏ k ∈ Finset.range M, (1 + AddMonoidAlgebra.single (2 * ((k + 1 : ℕ) : ℤ)) (1 : ℤ)) ^ 2) := by
      rw [PN, Finset.prod_mul_distrib, map_mul, map_prod, map_prod]
      have hp1 : (∏ k ∈ Finset.range (M + 1), evalQ ev1 hev1_0 hev1_add 1 (1 + zm 1 (2 * (k : ℤ) + 1))) =
          (1 + AddMonoidAlgebra.single (2 * (M : ℤ) + 2) (1 : ℤ)) *
          (∏ k ∈ Finset.range M, (1 + AddMonoidAlgebra.single (2 * ((k + 1 : ℕ) : ℤ)) (1 : ℤ))) := by
        rw [Finset.prod_range_succ, mul_comm]
        congr 1
        · rw [map_add, map_one, evalQ_zm]; dsimp only [ev1]; rw [Units.val_one]
          rw [show 2 * (M : ℤ) + 1 + 1 * 1 = 2 * (M : ℤ) + 2 by ring]
        · refine Finset.prod_congr rfl fun k _ => ?_
          rw [map_add, map_one, evalQ_zm]; dsimp only [ev1]; rw [Units.val_one]
          rw [show 2 * (k : ℤ) + 1 + 1 * 1 = 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring]
      have hp2 : (∏ k ∈ Finset.range (M + 1), evalQ ev1 hev1_0 hev1_add 1 (1 + zm (-1) (2 * (k : ℤ) + 1))) =
          2 • (∏ k ∈ Finset.range M, (1 + AddMonoidAlgebra.single (2 * ((k + 1 : ℕ) : ℤ)) (1 : ℤ))) := by
        rw [Finset.prod_range_succ']
        have h0 : evalQ ev1 hev1_0 hev1_add 1 (1 + zm (-1) (2 * ((0 : ℕ) : ℤ) + 1)) =
            (2 : ℕ) • (1 : AddMonoidAlgebra ℤ ℤ) := by
          rw [map_add, map_one, evalQ_zm]; dsimp only [ev1]; rw [Units.val_one]
          have h0z : 2 * ((0 : ℕ) : ℤ) + 1 + 1 * -1 = 0 := by norm_num
          rw [h0z, ← AddMonoidAlgebra.one_def, two_smul]
        rw [h0, mul_smul_comm, mul_one]
        congr 1
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [map_add, map_one, evalQ_zm]; dsimp only [ev1]; rw [Units.val_one]; congr 2; push_cast; ring
      rw [hp1, hp2, Finset.prod_pow, mul_smul_comm]
      congr 1; ring
    have hnn : ∀ K : ℕ, ∀ z : ℤ, z < 0 →
        (∏ k ∈ Finset.range K, (1 + AddMonoidAlgebra.single (2 * ((k + 1 : ℕ) : ℤ)) (1 : ℤ)) ^ 2).coeff z = 0 := by
      intro K
      induction K with
      | zero =>
        intro z hz; simp only [Finset.prod_range_zero, AddMonoidAlgebra.one_def,
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (by omega : (0 : ℤ) ≠ z)]
      | succ K ih =>
        intro z hz
        rw [Finset.prod_range_succ]
        set P := ∏ k ∈ Finset.range K, (1 + AddMonoidAlgebra.single (2 * ((k + 1 : ℕ) : ℤ)) (1 : ℤ)) ^ 2
        set s := AddMonoidAlgebra.single (2 * ((K + 1 : ℕ) : ℤ)) (1 : ℤ)
        have hstep : ∀ p : AddMonoidAlgebra ℤ ℤ, (∀ w < 0, p.coeff w = 0) →
            ∀ w < 0, (p + p * s).coeff w = 0 := by
          intro p hp w hw
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp w hw, zero_add,
            AddMonoidAlgebra.coeff_mul_single_apply, mul_one, hp _ (by omega)]
        rw [show P * (1 + s) ^ 2 = (P + P * s) + (P + P * s) * s by ring]
        exact hstep (P + P * s) (hstep P ih) z hz
    have hcast : ∀ K : ℕ, ∀ r : ℕ,
        (∏ k ∈ Finset.range K, (1 + AddMonoidAlgebra.single (2 * ((k + 1 : ℕ) : ℤ)) (1 : ℤ)) ^ 2).coeff (r : ℤ) =
          PowerSeries.coeff r (∏ k ∈ Finset.range K, ((1 : PowerSeries ℤ) + X ^ (2 * (k + 1))) ^ 2) := by
      intro K
      induction K with
      | zero =>
        intro r; simp only [Finset.prod_range_zero, PowerSeries.coeff_one, AddMonoidAlgebra.one_def,
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases hr : r = 0
        · subst hr; simp
        · rw [if_neg (by omega), if_neg hr]
      | succ K ih =>
        intro r
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        set P := ∏ k ∈ Finset.range K, (1 + AddMonoidAlgebra.single (2 * ((k + 1 : ℕ) : ℤ)) (1 : ℤ)) ^ 2
        set Q := ∏ k ∈ Finset.range K, ((1 : PowerSeries ℤ) + X ^ (2 * (k + 1))) ^ 2
        set s := AddMonoidAlgebra.single (2 * ((K + 1 : ℕ) : ℤ)) (1 : ℤ)
        set t : PowerSeries ℤ := X ^ (2 * (K + 1))
        have h1 : P * (1 + s) ^ 2 = P + 2 • (P * s) + (P * s) * s := by rw [sq, two_smul]; ring
        have h2 : Q * (1 + t) ^ 2 = Q + 2 • (Q * t) + (Q * t) * t := by rw [sq, two_smul]; ring
        rw [h1, h2]
        simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul, Finsupp.add_apply,
          Finsupp.smul_apply, map_add, map_nsmul, ih r]
        have hPs1 : (P * s).coeff (r : ℤ) = P.coeff ((r : ℤ) - 2 * ((K + 1 : ℕ) : ℤ)) := by
          dsimp only [s]; rw [AddMonoidAlgebra.coeff_mul_single_apply, mul_one, ← sub_eq_add_neg]
        have hPs2 : ((P * s) * s).coeff (r : ℤ) =
            P.coeff ((r : ℤ) - 2 * ((K + 1 : ℕ) : ℤ) - 2 * ((K + 1 : ℕ) : ℤ)) := by
          dsimp only [s]; rw [AddMonoidAlgebra.coeff_mul_single_apply, mul_one, ← sub_eq_add_neg,
            AddMonoidAlgebra.coeff_mul_single_apply, mul_one, ← sub_eq_add_neg]
        rw [hPs1, hPs2]
        have hP1 : P.coeff ((r : ℤ) - 2 * ((K + 1 : ℕ) : ℤ)) = PowerSeries.coeff r (Q * t) := by
          rw [PowerSeries.coeff_mul_X_pow']
          by_cases hle : 2 * (K + 1) ≤ r
          · rw [if_pos hle, show (r : ℤ) - 2 * ((K + 1 : ℕ) : ℤ) = ((r - 2 * (K + 1) : ℕ) : ℤ) by omega, ih]
          · rw [if_neg hle]; exact hnn K _ (by omega)
        have hP2 : P.coeff ((r : ℤ) - 2 * ((K + 1 : ℕ) : ℤ) - 2 * ((K + 1 : ℕ) : ℤ)) =
            PowerSeries.coeff r (Q * t * t) := by
          rw [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow']
          by_cases hle1 : 2 * (K + 1) ≤ r
          · rw [if_pos hle1]
            by_cases hle2 : 2 * (K + 1) ≤ r - 2 * (K + 1)
            · rw [if_pos hle2, show (r : ℤ) - 2 * ((K + 1 : ℕ) : ℤ) - 2 * ((K + 1 : ℕ) : ℤ) =
                ((r - 2 * (K + 1) - 2 * (K + 1) : ℕ) : ℤ) by omega, ih]
            · rw [if_neg hle2]; exact hnn K _ (by omega)
          · rw [if_neg hle1]; exact hnn K _ (by omega)
        rw [hP1, hP2]
    have hval := evalQ_PN_apply ev1 hev1_0 hev1_add 1 (M + 1) ((2 * n : ℕ) : ℤ)
    rw [hprod_eval, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, add_mul, one_mul,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single_mul_apply,
      one_mul, show -(2 * (M : ℤ) + 2) + ((2 * n : ℕ) : ℤ) = ((2 * n : ℕ) : ℤ) - (2 * (M : ℤ) + 2) by ring,
      hnn M (((2 * n : ℕ) : ℤ) - (2 * (M : ℤ) + 2)) (by omega), add_zero, hcast M (2 * n)] at hval
    have hrhs :
        (∑ m ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ),
          (((PN (M + 1)).coeff (m, ((2 * n : ℕ) : ℤ) - 1 * m) : ℤ) : ℤ) * (ev1 m : ℤ)) =
        2 * PowerSeries.coeff (2 * n) (A_ser * substPow 2 psiZ) := by
      have hterm : ∀ m ∈ Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ),
          (((PN (M + 1)).coeff (m, ((2 * n : ℕ) : ℤ) - 1 * m) : ℤ) : ℤ) * (ev1 m : ℤ) =
            cZ 0 (((2 * n : ℕ) : ℤ) - (m ^ 2 + m)) := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        dsimp only [ev1]
        simp only [one_mul, Units.val_one, mul_one]
        by_cases hbound : ((2 * n : ℕ) : ℤ) - m < 2 * ((M + 1 : ℕ) : ℤ) + 1
        · rw [PN_eq_cZ (M + 1) m _ hbound, cZ_eq_cZ0]; congr 1; ring
        · omega
      rw [Finset.sum_congr rfl hterm]
      let J := Finset.Icc (-((2 * n + 1 : ℕ) : ℤ)) ((2 * n : ℕ) : ℤ)
      have hsub : J ⊆ Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) := by
        intro m hm; simp only [J, Finset.mem_Icc] at hm ⊢; omega
      rw [← Finset.sum_subset hsub]
      · have hpart : J = (Finset.Icc (0 : ℤ) (2 * n : ℕ)) ∪
            (Finset.Icc (-((2 * n + 1 : ℕ) : ℤ)) (-1)) := by
          ext m; simp only [J, Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj : Disjoint (Finset.Icc (0 : ℤ) (2 * n : ℕ))
            (Finset.Icc (-((2 * n + 1 : ℕ) : ℤ)) (-1)) := by
          rw [Finset.disjoint_left]; intro m h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
        rw [hpart, Finset.sum_union hdisj]
        have hbij : (∑ m ∈ Finset.Icc (-((2 * n + 1 : ℕ) : ℤ)) (-1),
            cZ 0 (((2 * n : ℕ) : ℤ) - (m ^ 2 + m))) =
            ∑ m ∈ Finset.Icc (0 : ℤ) (2 * n : ℕ), cZ 0 (((2 * n : ℕ) : ℤ) - (m ^ 2 + m)) := by
          refine Finset.sum_bij (fun m _ => -1 - m) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
          · intro a _ b _ h; omega
          · intro m hm; rw [Finset.mem_Icc] at hm
            exact ⟨-1 - m, Finset.mem_Icc.mpr (by omega), by omega⟩
          · intro m _; congr 1; ring
        rw [hbij, ← two_mul]
        congr 1
        rw [PowerSeries.coeff_mul]
        have hsum_nat : (∑ m ∈ Finset.Icc (0 : ℤ) (2 * n : ℕ),
            cZ 0 (((2 * n : ℕ) : ℤ) - (m ^ 2 + m))) =
            ∑ j ∈ Finset.range (2 * n + 1), cZ 0 (((2 * n : ℕ) : ℤ) - ((2 * tri j : ℕ) : ℤ)) := by
          symm
          refine Finset.sum_bij (fun j _ => (j : ℤ)) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
          · intro a _ b _ h; omega
          · intro m hm; rw [Finset.mem_Icc] at hm
            exact ⟨m.toNat, Finset.mem_range.mpr (by omega), by omega⟩
          · intro j _
            congr 1
            have ht := two_mul_tri j
            have : ((2 * tri j : ℕ) : ℤ) = (j : ℤ) ^ 2 + (j : ℤ) := by
              rw [ht]; push_cast; ring
            rw [this]
        rw [hsum_nat]
        symm
        have htri_inj : ∀ j₁ j₂ : ℕ, tri j₁ = tri j₂ → j₁ = j₂ := by
          intro j₁ j₂ h
          have h1 := two_mul_tri j₁
          have h2 := two_mul_tri j₂
          nlinarith
        have hstep : ∀ x ∈ HasAntidiagonal.antidiagonal (2 * n),
            PowerSeries.coeff x.1 A_ser * PowerSeries.coeff x.2 (substPow 2 psiZ) =
            ∑ j ∈ Finset.range (2 * n + 1),
              if 2 * tri j = x.2 then cZ 0 x.1 else 0 := by
          intro x hx
          have hsum : x.1 + x.2 = 2 * n := by simpa using hx
          rw [A_ser, PowerSeries.coeff_mk, coeff_substPow]
          by_cases h2 : 2 ∣ x.2
          · rw [if_pos h2, hcoeff_psiZ]
            by_cases hex : ∃ j : ℕ, tri j = x.2 / 2
            · rw [if_pos hex, mul_one]
              obtain ⟨j, hj⟩ := hex
              have h2j : 2 * tri j = x.2 := by omega
              have hjlt : j < 2 * n + 1 := by
                have ht := two_mul_tri j
                nlinarith
              rw [Finset.sum_eq_single j]
              · rw [if_pos h2j]
              · intro j' _ hne; rw [if_neg]; intro h'; exact hne (htri_inj j' j (by omega))
              · intro hnot; exact absurd (Finset.mem_range.mpr hjlt) hnot
            · rw [if_neg hex, mul_zero]
              symm; refine Finset.sum_eq_zero fun j _ => ?_
              rw [if_neg]; intro h'; exact hex ⟨j, by omega⟩
          · rw [if_neg h2, mul_zero]
            symm; refine Finset.sum_eq_zero fun j _ => ?_
            rw [if_neg]; intro h'; exact h2 ⟨tri j, h'.symm⟩
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hle : 2 * tri j ≤ 2 * n
        · rw [Finset.sum_eq_single (2 * n - 2 * tri j, 2 * tri j)]
          · rw [if_pos rfl]; congr 1; omega
          · intro x hx hne
            have hsum : x.1 + x.2 = 2 * n := by simpa using hx
            rw [if_neg]; intro h'; apply hne; ext <;> dsimp only <;> omega
          · intro hnot; exfalso; exact hnot (by simpa using (by omega : 2 * n - 2 * tri j + 2 * tri j = 2 * n))
        · rw [cZ_zero_of_lt_sq 0 _ (by omega)]
          refine Finset.sum_eq_zero fun x hx => ?_
          have hsum : x.1 + x.2 = 2 * n := by simpa using hx
          rw [if_neg]; omega
      · intro m _ hnot
        simp only [J, Finset.mem_Icc] at hnot
        have hlt : ((2 * n : ℕ) : ℤ) - (m ^ 2 + m) < 0 := by
          push_cast at hnot ⊢
          have hpos : (0 : ℤ) ≤ n := Nat.cast_nonneg n
          rcases lt_or_ge m (-(2 * (n : ℤ) + 1)) with h | h
          · have hm : m ≤ -(2 * (n : ℤ) + 2) := by omega
            nlinarith
          · have h2 : 2 * (n : ℤ) + 1 ≤ m := by omega
            nlinarith
        exact cZ_zero_of_lt_sq 0 _ hlt
    simp only [Int.cast_id] at hval
    rw [hrhs, nsmul_eq_mul] at hval
    have hMsub : M + 1 - 1 = M := Nat.add_sub_cancel M 1
    rw [hMsub]
    omega
  let E := PowerSeries.pentagonalSeries ℤ
  ext n
  have hE : ∀ᶠ s : Finset ℕ in Filter.atTop,
      ∀ d ≤ n, PowerSeries.coeff d (∏ i ∈ s, ((1 : PowerSeries ℤ) - X ^ (i + 1))) =
        PowerSeries.coeff d E := by
    have hall : ∀ d ∈ Finset.range (n + 1), ∀ᶠ s : Finset ℕ in Filter.atTop,
        PowerSeries.coeff d (∏ i ∈ s, ((1 : PowerSeries ℤ) - X ^ (i + 1))) =
          PowerSeries.coeff d E :=
      fun d _ => PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ d
    filter_upwards [(Finset.eventually_all (Finset.range (n + 1))).mpr hall] with s hs d hd
    exact hs d (Finset.mem_range.mpr (by omega))
  obtain ⟨s0, hs0⟩ := Filter.eventually_atTop.mp hE
  let N : ℕ := max (2 * n + 4) (s0.sup id + 2)
  have hsN : ∀ d ≤ n,
      PowerSeries.coeff d (∏ i ∈ Finset.range (N - 1), ((1 : PowerSeries ℤ) - X ^ (i + 1))) =
        PowerSeries.coeff d E := by
    refine hs0 (Finset.range (N - 1)) fun i hi => ?_
    have hle : i ≤ s0.sup id := Finset.le_sup (f := id) hi
    exact Finset.mem_range.mpr (by omega)
  have hpsi_int : PowerSeries.coeff n psiZ =
      PowerSeries.coeff n (E * ∏ k ∈ Finset.range (N - 1), ((1 : PowerSeries ℤ) + X ^ (k + 1)) ^ 2) := by
    have h1 : substPow 2 psiZ = substPow 2 E * (A_ser * substPow 2 psiZ) := by
      calc substPow 2 psiZ = 1 * substPow 2 psiZ := (one_mul _).symm
        _ = (A_ser * substPow 2 E) * substPow 2 psiZ := by rw [A_ser_mul_pentagonal_two]
        _ = substPow 2 E * (A_ser * substPow 2 psiZ) := by ring
    have hc := congr_arg (PowerSeries.coeff (2 * n)) h1
    rw [coeff_substPow, if_pos (dvd_mul_right 2 n), Nat.mul_div_cancel_left n (by omega)] at hc
    rw [hc, PowerSeries.coeff_mul]
    have hsub_prod :
        substPow 2 (E * ∏ k ∈ Finset.range (N - 1), ((1 : PowerSeries ℤ) + X ^ (k + 1)) ^ 2) =
        substPow 2 E * ∏ k ∈ Finset.range (N - 1), ((1 : PowerSeries ℤ) + X ^ (2 * (k + 1))) ^ 2 := by
      rw [substPow_mul 2 (by omega), substPow_prod 2 (by omega)]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [sq, sq, substPow_mul 2 (by omega), substPow_add, substPow_one 2 (by omega),
        substPow_X_pow 2 (k + 1) (by omega)]
    have hc2 : PowerSeries.coeff n (E * ∏ k ∈ Finset.range (N - 1), ((1 : PowerSeries ℤ) + X ^ (k + 1)) ^ 2) =
        PowerSeries.coeff (2 * n)
          (substPow 2 E * ∏ k ∈ Finset.range (N - 1), ((1 : PowerSeries ℤ) + X ^ (2 * (k + 1))) ^ 2) := by
      rw [← hsub_prod, coeff_substPow, if_pos (dvd_mul_right 2 n), Nat.mul_div_cancel_left n (by omega)]
    rw [hc2, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsum : x.1 + x.2 = 2 * n := by simpa using hx
    by_cases h2 : 2 ∣ x.1
    · obtain ⟨a, ha⟩ := h2
      have hb : ∃ b, x.2 = 2 * b := ⟨n - a, by omega⟩
      obtain ⟨b, hb⟩ := hb
      rw [hb, heval_q b N (by omega)]
    · rw [coeff_substPow, if_neg h2, zero_mul, zero_mul]
  have hcast_psi : ((PowerSeries.coeff n psiZ : ℤ) : ZMod 2) = PowerSeries.coeff n psi := by
    rw [hcoeff_psiZ, coeff_psi]
    split_ifs <;> simp
  rw [← hcast_psi, hpsi_int]
  have hmap_eq :
      PowerSeries.map (Int.castRingHom (ZMod 2))
        (E * ∏ k ∈ Finset.range (N - 1), ((1 : PowerSeries ℤ) + X ^ (k + 1)) ^ 2) =
      PowerSeries.pentagonalSeries (ZMod 2) *
        (∏ k ∈ Finset.range (N - 1), ((1 : PowerSeries (ZMod 2)) - X ^ (k + 1))) ^ 2 := by
    rw [map_mul, map_prod]
    congr 1
    · ext d
      rw [PowerSeries.coeff_map]
      by_cases hm : d ∈ Set.range pentagonal
      · obtain ⟨k, rfl⟩ := hm
        rw [PowerSeries.coeff_pentagonalSeries_pentagonal, PowerSeries.coeff_pentagonalSeries_pentagonal]
        simp
      · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hm,
          PowerSeries.coeff_pentagonalSeries_eq_zero (ZMod 2) hm, map_zero]
    · rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [map_pow, map_add, map_one, map_pow, PowerSeries.map_X]
      congr 1
      ext d
      rw [map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
      have : ∀ a b : ZMod 2, a + b = a - b := by intro a b; fin_cases a <;> fin_cases b <;> rfl
      exact this _ _
  change PowerSeries.coeff n (PowerSeries.map (Int.castRingHom (ZMod 2)) _) = _
  rw [hmap_eq, show PowerSeries.pentagonalSeries (ZMod 2) ^ 3 =
    PowerSeries.pentagonalSeries (ZMod 2) * (PowerSeries.pentagonalSeries (ZMod 2) *
      PowerSeries.pentagonalSeries (ZMod 2)) by ring, sq]
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hsum : x.1 + x.2 = n := by simpa using hx
  congr 1
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hsum2 : y.1 + y.2 = x.2 := by simpa using hy
  have hprod_d : ∀ d ≤ n,
      PowerSeries.coeff d (∏ k ∈ Finset.range (N - 1), ((1 : PowerSeries (ZMod 2)) - X ^ (k + 1))) =
      PowerSeries.coeff d (PowerSeries.pentagonalSeries (ZMod 2)) := by
    intro d hd
    have h1 := congr_arg (Int.castRingHom (ZMod 2)) (hsN d hd)
    have hL : (Int.castRingHom (ZMod 2))
        (PowerSeries.coeff d (∏ i ∈ Finset.range (N - 1), ((1 : PowerSeries ℤ) - X ^ (i + 1)))) =
        PowerSeries.coeff d (∏ i ∈ Finset.range (N - 1), ((1 : PowerSeries (ZMod 2)) - X ^ (i + 1))) := by
      rw [← PowerSeries.coeff_map, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_sub, map_one, map_pow, PowerSeries.map_X]
    have hR : (Int.castRingHom (ZMod 2)) (PowerSeries.coeff d E) =
        PowerSeries.coeff d (PowerSeries.pentagonalSeries (ZMod 2)) := by
      by_cases hm : d ∈ Set.range pentagonal
      · obtain ⟨k, rfl⟩ := hm
        rw [PowerSeries.coeff_pentagonalSeries_pentagonal, PowerSeries.coeff_pentagonalSeries_pentagonal]
        simp
      · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hm,
          PowerSeries.coeff_pentagonalSeries_eq_zero (ZMod 2) hm, map_zero]
    rw [hL, hR] at h1
    exact h1
  rw [hprod_d y.1 (by omega), hprod_d y.2 (by omega)]

end ProofA192718R1H1

theorem OMA.solution : OMA.R_oeis_a192718_R1.H1 := by
  intro g hg m _
  refine ProofA192718R1H1.coeff_16m15_eq_zero_of_oddHalf_Sig_psi ?_ g hg m
  rw [ProofA192718R1H1.psi_eq_pentagonal_cube]
  exact ProofA192718R1H1.oddHalf_Sig_mul_pentagonal_cube

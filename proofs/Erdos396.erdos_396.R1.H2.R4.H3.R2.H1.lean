import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R2
import Mathlib

/-!
# Power-Saving Small-Prime Exceptional Set (`Erdos396.R1.H2.R4.H3.R2.H1`)

For `L ≥ 6`, let `B = Nat.log 2 (2 * L) + 1`, `d' = 4 * (2 * L + 2)`, `d = B * d'`,
`T = 2 * L * (2 * L + 2)`. For `t ≥ T`, `N = 2 ^ (d * t)`, `R = d' * t`, and each prime
`p ≤ 2 * L`:
1. At most `2 * L * 2 ^ ((d - 2) * t)` values `m < N` satisfy `p ^ (2 * t) ∣ m + 1 + j`
   for some `j < L`; otherwise `((m + L).descFactorial L).factorization p ≤ 2 * L * t`.
2. By Kummer's theorem, `((m + L).centralBinom).factorization p` is at least the number of
   large base-`p` digits (`p ≤ 2 * d_r`) among the bottom `R` digits of `m + L`.
3. By the exact rational product identity
   `∑ v : Fin R → Fin p, (1 / 2 : ℚ) ^ (#large v) = ((p + s_p) / 2) ^ R ≤ (5 * p / 6) ^ R`
   and `(5 / 6) ^ 4 ≤ 1 / 2`, at most `2 * 2 ^ ((d - 2) * t)` values `m < N` have fewer
   than `2 * L * t` large digits.
Summing over primes `p ≤ 2 * L` gives `≤ 2 * L * (2 * L + 2) * 2 ^ ((d - 2) * t) ≤ 2 ^ ((d - 1) * t)`.
-/

namespace R1H2R4H3R2H1

open Finset
open scoped BigOperators

private lemma descFactorial_eq_prod :
    ∀ L m : ℕ, (m + L).descFactorial L = ∏ j ∈ range L, (m + 1 + j)
  | 0, _ => by simp
  | L + 1, m => by
    rw [Nat.descFactorial_succ, show m + (L + 1) - L = m + 1 by omega,
        show m + (L + 1) = (m + 1) + L by omega, descFactorial_eq_prod L (m + 1),
        prod_range_succ']
    rw [mul_comm]
    congr 1
    refine prod_congr rfl fun j _ => by omega

private lemma mod_eq_of_add_mod_eq {q L a b : ℕ} (hq : 0 < q)
    (h : (a + L) % q = (b + L) % q) : a % q = b % q := by
  have ha : (a % q + L % q) % q = (a + L) % q := (Nat.add_mod a L q).symm
  have hb : (b % q + L % q) % q = (b + L) % q := (Nat.add_mod b L q).symm
  have h1 : (a % q + L % q) % q = (b % q + L % q) % q := by rw [ha, hb, h]
  have hau : a % q < q := Nat.mod_lt a hq
  have hbu : b % q < q := Nat.mod_lt b hq
  have hLu : L % q < q := Nat.mod_lt L hq
  by_cases hca : a % q + L % q < q <;> by_cases hcb : b % q + L % q < q
  · rw [Nat.mod_eq_of_lt hca, Nat.mod_eq_of_lt hcb] at h1; omega
  · rw [Nat.mod_eq_of_lt hca, Nat.mod_eq_sub_mod (by omega : q ≤ b % q + L % q),
        Nat.mod_eq_of_lt (by omega : b % q + L % q - q < q)] at h1
    omega
  · rw [Nat.mod_eq_of_lt hcb, Nat.mod_eq_sub_mod (by omega : q ≤ a % q + L % q),
        Nat.mod_eq_of_lt (by omega : a % q + L % q - q < q)] at h1
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : q ≤ a % q + L % q),
        Nat.mod_eq_of_lt (by omega : a % q + L % q - q < q),
        Nat.mod_eq_sub_mod (by omega : q ≤ b % q + L % q),
        Nat.mod_eq_of_lt (by omega : b % q + L % q - q < q)] at h1
    omega

private lemma card_range_filter_dvd_add (N q c : ℕ) (hq : 0 < q) :
    ((range N).filter fun m => q ∣ m + c).card ≤ N / q + 1 := by
  have hmap : Set.MapsTo (fun m => m / q)
      (((range N).filter fun m => q ∣ m + c) : Set ℕ)
      ((range (N / q + 1)) : Set ℕ) := by
    intro m hm
    have hmN : m < N := mem_range.1 (mem_filter.1 (mem_coe.1 hm)).1
    exact mem_coe.2 (mem_range.2
      (Nat.lt_succ_of_le (Nat.div_le_div_right hmN.le)))
  have hinj : Set.InjOn (fun m => m / q)
      (((range N).filter fun m => q ∣ m + c) : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ hdiv
    have hd₁ : q ∣ m₁ + c := (mem_filter.1 (mem_coe.1 hm₁)).2
    have hd₂ : q ∣ m₂ + c := (mem_filter.1 (mem_coe.1 hm₂)).2
    have hmod_add : (m₁ + c) % q = (m₂ + c) % q := by
      rw [Nat.mod_eq_zero_of_dvd hd₁, Nat.mod_eq_zero_of_dvd hd₂]
    have hmod : m₁ % q = m₂ % q := mod_eq_of_add_mod_eq hq hmod_add
    have e1 := Nat.div_add_mod m₁ q
    have e2 := Nat.div_add_mod m₂ q
    dsimp only at hdiv
    rw [hdiv, hmod] at e1
    omega
  simpa using card_le_card_of_injOn (fun m => m / q) hmap hinj

private lemma mod_pow_succ_eq (p R x : ℕ) (hp : 0 < p) :
    x % p ^ (R + 1) = x % p ^ R + p ^ R * ((x / p ^ R) % p) := by
  have hpr : 0 < p ^ R := pow_pos hp R
  have hlt1 : x % p ^ R < p ^ R := Nat.mod_lt x hpr
  have hlt2 : (x / p ^ R) % p < p := Nat.mod_lt _ hp
  have hlt : x % p ^ R + p ^ R * ((x / p ^ R) % p) < p ^ (R + 1) := by
    rw [pow_succ]
    have : (x / p ^ R) % p + 1 ≤ p := hlt2
    nlinarith
  have hdecomp : x = (x % p ^ R + p ^ R * ((x / p ^ R) % p)) +
      p ^ (R + 1) * ((x / p ^ R) / p) := by
    have h1 := Nat.mod_add_div x (p ^ R)
    have h2 := Nat.mod_add_div (x / p ^ R) p
    rw [pow_succ]
    nlinarith
  conv_lhs => rw [hdecomp]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma mod_pow_eq_of_digits_eq (p : ℕ) (hp : 0 < p) :
    ∀ R a b : ℕ, (∀ r < R, (a / p ^ r) % p = (b / p ^ r) % p) → a % p ^ R = b % p ^ R
  | 0, a, b, _ => by simp [Nat.mod_one]
  | R + 1, a, b, h => by
    rw [mod_pow_succ_eq p R a hp, mod_pow_succ_eq p R b hp,
        mod_pow_eq_of_digits_eq p hp R a b (fun r hr => h r (Nat.lt_succ_of_lt hr)),
        h R (Nat.lt_succ_self R)]

private lemma largeDigits_le_factorization_centralBinom {p : ℕ} (hp : p.Prime) (R n : ℕ) :
    ((range R).filter fun r => p ≤ 2 * ((n / p ^ r) % p)).card ≤
      n.centralBinom.factorization p := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_add_one (Nat.log p (n + n)))]
  have hmap : Set.MapsTo (fun r => r + 1)
      (((range R).filter fun r => p ≤ 2 * ((n / p ^ r) % p)) : Set ℕ)
      (((Finset.Ico 1 (Nat.log p (n + n) + 1)).filter fun k =>
          p ^ k ≤ n % p ^ k + n % p ^ k) : Set ℕ) := by
    intro r hr
    have hdig : p ≤ 2 * ((n / p ^ r) % p) := (mem_filter.1 (mem_coe.1 hr)).2
    have hdiv : (n % p ^ (r + 1)) / p ^ r = (n / p ^ r) % p := by
      rw [pow_succ, Nat.mod_mul_right_div_self]
    have hrem : ((n / p ^ r) % p) * p ^ r ≤ n % p ^ (r + 1) := by
      rw [← hdiv]
      exact Nat.div_mul_le_self (n % p ^ (r + 1)) (p ^ r)
    have hcarry : p ^ (r + 1) ≤ n % p ^ (r + 1) + n % p ^ (r + 1) := by
      calc p ^ (r + 1) = p * p ^ r := by rw [pow_succ']
        _ ≤ (2 * ((n / p ^ r) % p)) * p ^ r := Nat.mul_le_mul_right (p ^ r) hdig
        _ = ((n / p ^ r) % p) * p ^ r + ((n / p ^ r) % p) * p ^ r := by ring
        _ ≤ n % p ^ (r + 1) + n % p ^ (r + 1) := Nat.add_le_add hrem hrem
    have hle_two : p ^ (r + 1) ≤ n + n :=
      hcarry.trans (Nat.add_le_add (Nat.mod_le _ _) (Nat.mod_le _ _))
    have hlog : r + 1 ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp.one_lt hle_two
    dsimp only
    exact mem_coe.2 (mem_filter.2
      ⟨mem_Ico.2 ⟨by omega, by omega⟩, hcarry⟩)
  have hinj : Set.InjOn (fun r => r + 1)
      (((range R).filter fun r => p ≤ 2 * ((n / p ^ r) % p)) : Set ℕ) :=
    fun _ _ _ _ h => Nat.succ.inj h
  exact card_le_card_of_injOn (fun r => r + 1) hmap hinj

private lemma sum_pow_half_digit_vec {p : ℕ} (hp : p.Prime) (R : ℕ) :
    ∑ v : Fin R → Fin p,
      (1 / 2 : ℚ) ^ ((univ.filter fun r : Fin R => p ≤ 2 * (v r).val).card) ≤
      (5 / 6 : ℚ) ^ R * (p : ℚ) ^ R := by
  have hprod :
      ∑ v : Fin R → Fin p,
        (1 / 2 : ℚ) ^ ((univ.filter fun r : Fin R => p ≤ 2 * (v r).val).card) =
      ∏ _r : Fin R, ∑ x : Fin p, (if p ≤ 2 * x.val then (1 / 2 : ℚ) else 1) := by
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [prod_ite, prod_const_one, mul_one, prod_const]
  rw [hprod, prod_const, card_univ, Fintype.card_fin, ← mul_pow]
  have hcoord :
      ∑ x : Fin p, (if p ≤ 2 * x.val then (1 / 2 : ℚ) else 1) ≤ (5 / 6 : ℚ) * (p : ℚ) := by
    let Ssmall := univ.filter fun x : Fin p => ¬ (p ≤ 2 * x.val)
    let Slarge := univ.filter fun x : Fin p => p ≤ 2 * x.val
    have hsplit : Slarge.card + Ssmall.card = p := by
      rw [← card_union_of_disjoint]
      · have hu : Slarge ∪ Ssmall = univ := by
          ext x; simp only [Slarge, Ssmall, mem_union, mem_filter, mem_univ,
            true_and]; tauto
        rw [hu, card_univ, Fintype.card_fin]
      · exact disjoint_left.2 fun x h1 h2 =>
          (mem_filter.1 h2).2 (mem_filter.1 h1).2
    have hsum :
        ∑ x : Fin p, (if p ≤ 2 * x.val then (1 / 2 : ℚ) else 1) =
          (Slarge.card : ℚ) * (1 / 2 : ℚ) + (Ssmall.card : ℚ) := by
      rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    have hSsmall : Ssmall.card ≤ (p + 1) / 2 := by
      have hmap : Set.MapsTo (fun x : Fin p => x.val) (Ssmall : Set (Fin p))
          ((range ((p + 1) / 2)) : Set ℕ) := by
        intro x hx
        have hlt : ¬ p ≤ 2 * x.val := (mem_filter.1 (mem_coe.1 hx)).2
        dsimp only
        exact mem_coe.2 (mem_range.2 (by omega))
      have hinj : Set.InjOn (fun x : Fin p => x.val) (Ssmall : Set (Fin p)) :=
        fun _ _ _ _ h => Fin.ext h
      simpa using card_le_card_of_injOn (fun x : Fin p => x.val) hmap hinj
    have h3s : 3 * Ssmall.card ≤ 2 * p := by
      have hp2 : 2 ≤ p := hp.two_le
      omega
    have hsplitQ : (Slarge.card : ℚ) + (Ssmall.card : ℚ) = (p : ℚ) := by exact_mod_cast hsplit
    have h3sQ : 3 * (Ssmall.card : ℚ) ≤ 2 * (p : ℚ) := by exact_mod_cast h3s
    rw [hsum]
    linarith
  have hnn : 0 ≤ ∑ x : Fin p, (if p ≤ 2 * x.val then (1 / 2 : ℚ) else 1) :=
    sum_nonneg fun x _ => by split_ifs <;> norm_num
  exact pow_le_pow_left₀ hnn hcoord R

private lemma card_bad_digits_le {p : ℕ} (hp : p.Prime) (L N R K : ℕ)
    (hpR : p ^ R ≤ N) :
    (((range N).filter fun m =>
        ((range R).filter fun r => p ≤ 2 * (((m + L) / p ^ r) % p)).card < K).card : ℚ) ≤
      2 * (N : ℚ) * (2 : ℚ) ^ K * (5 / 6 : ℚ) ^ R := by
  let vecOf : ℕ → (Fin R → Fin p) := fun m r => ⟨((m + L) / p ^ r.val) % p, Nat.mod_lt _ hp.pos⟩
  let BadM := (range N).filter fun m =>
    ((range R).filter fun r => p ≤ 2 * (((m + L) / p ^ r) % p)).card < K
  let BadV := (univ : Finset (Fin R → Fin p)).filter fun v =>
    (univ.filter fun r : Fin R => p ≤ 2 * (v r).val).card < K
  have hmaps : ∀ m ∈ BadM, vecOf m ∈ BadV := by
    intro m hm
    have hlt := (mem_filter.1 hm).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have hcard_eq :
        (univ.filter fun r : Fin R => p ≤ 2 * (vecOf m r).val).card =
          ((range R).filter fun r => p ≤ 2 * (((m + L) / p ^ r) % p)).card := by
      refine card_bij (fun r _ => r.val) ?_ ?_ ?_
      · intro r hr
        exact mem_filter.2 ⟨mem_range.2 r.isLt, (mem_filter.1 hr).2⟩
      · intro r₁ _ r₂ _ h; exact Fin.ext h
      · intro r hr
        obtain ⟨hrR, hdig⟩ := mem_filter.1 hr
        exact ⟨⟨r, mem_range.1 hrR⟩,
          mem_filter.2 ⟨mem_univ _, hdig⟩, rfl⟩
    rw [hcard_eq]
    exact hlt
  have hfiber : ∀ v ∈ BadV, (BadM.filter fun m => vecOf m = v).card ≤ N / p ^ R + 1 := by
    intro v _
    have hq : 0 < p ^ R := pow_pos hp.pos R
    have hmap : Set.MapsTo (fun m => m / p ^ R)
        ((BadM.filter fun m => vecOf m = v) : Set ℕ)
        ((range (N / p ^ R + 1)) : Set ℕ) := by
      intro m hm
      have hmN : m < N := mem_range.1
        (mem_filter.1 (mem_filter.1 (mem_coe.1 hm)).1).1
      exact mem_coe.2 (mem_range.2
        (Nat.lt_succ_of_le (Nat.div_le_div_right hmN.le)))
    have hinj : Set.InjOn (fun m => m / p ^ R)
        ((BadM.filter fun m => vecOf m = v) : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ hdiv
      have hv₁ : vecOf m₁ = v := (mem_filter.1 (mem_coe.1 hm₁)).2
      have hv₂ : vecOf m₂ = v := (mem_filter.1 (mem_coe.1 hm₂)).2
      have hdig : ∀ r < R, ((m₁ + L) / p ^ r) % p = ((m₂ + L) / p ^ r) % p := by
        intro r hr
        have h := congrFun (hv₁.trans hv₂.symm) ⟨r, hr⟩
        exact congrArg Fin.val h
      have hmod_add : (m₁ + L) % p ^ R = (m₂ + L) % p ^ R :=
        mod_pow_eq_of_digits_eq p hp.pos R (m₁ + L) (m₂ + L) hdig
      have hmod : m₁ % p ^ R = m₂ % p ^ R := mod_eq_of_add_mod_eq hq hmod_add
      have e1 := Nat.div_add_mod m₁ (p ^ R)
      have e2 := Nat.div_add_mod m₂ (p ^ R)
      dsimp only at hdiv
      rw [hdiv, hmod] at e1
      omega
    simpa using card_le_card_of_injOn (fun m => m / p ^ R) hmap hinj
  have hBadM_le : BadM.card ≤ BadV.card * (N / p ^ R + 1) := by
    rw [card_eq_sum_card_fiberwise hmaps]
    calc ∑ v ∈ BadV, (BadM.filter fun m => vecOf m = v).card
        ≤ ∑ _v ∈ BadV, (N / p ^ R + 1) := sum_le_sum hfiber
      _ = BadV.card * (N / p ^ R + 1) := by simp
  have hBadV_Q : (BadV.card : ℚ) ≤ (2 : ℚ) ^ K * (5 / 6 : ℚ) ^ R * (p : ℚ) ^ R := by
    have hmarkov : (BadV.card : ℚ) * (1 / 2 : ℚ) ^ K ≤
        ∑ v : Fin R → Fin p,
          (1 / 2 : ℚ) ^ ((univ.filter fun r : Fin R => p ≤ 2 * (v r).val).card) := by
      calc (BadV.card : ℚ) * (1 / 2 : ℚ) ^ K
          = ∑ _v ∈ BadV, (1 / 2 : ℚ) ^ K := by simp
        _ ≤ ∑ v ∈ BadV,
              (1 / 2 : ℚ) ^ ((univ.filter fun r : Fin R => p ≤ 2 * (v r).val).card) := by
            refine sum_le_sum fun v hv => ?_
            have hle : (univ.filter fun r : Fin R => p ≤ 2 * (v r).val).card ≤ K :=
              (mem_filter.1 hv).2.le
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
        _ ≤ ∑ v : Fin R → Fin p,
              (1 / 2 : ℚ) ^ ((univ.filter fun r : Fin R => p ≤ 2 * (v r).val).card) :=
            sum_le_sum_of_subset_of_nonneg (subset_univ BadV)
              (fun _ _ _ => by positivity)
    have hsum := hmarkov.trans (sum_pow_half_digit_vec hp R)
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ K)
    have hcancel : (2 : ℚ) ^ K * ((BadV.card : ℚ) * (1 / 2 : ℚ) ^ K) = (BadV.card : ℚ) := by
      have : (2 : ℚ) ^ K * (1 / 2 : ℚ) ^ K = 1 := by rw [← mul_pow]; norm_num
      linear_combination (BadV.card : ℚ) * this
    calc (BadV.card : ℚ)
        = (2 : ℚ) ^ K * ((BadV.card : ℚ) * (1 / 2 : ℚ) ^ K) := hcancel.symm
      _ ≤ (2 : ℚ) ^ K * ((5 / 6 : ℚ) ^ R * (p : ℚ) ^ R) := hmul
      _ = (2 : ℚ) ^ K * (5 / 6 : ℚ) ^ R * (p : ℚ) ^ R := by ring
  have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hpRQ : (0 : ℚ) < (p : ℚ) ^ R := pow_pos hpQ R
  have hdiv_le : ((N / p ^ R + 1 : ℕ) : ℚ) ≤ 2 * (N : ℚ) / (p : ℚ) ^ R := by
    have hq_pos : 0 < p ^ R := pow_pos hp.pos R
    have h1 : 1 ≤ N / p ^ R := Nat.div_pos hpR hq_pos
    have h2 : N / p ^ R + 1 ≤ 2 * (N / p ^ R) := by omega
    have h3 : (N / p ^ R) * p ^ R ≤ N := Nat.div_mul_le_self N (p ^ R)
    have h2Q : ((N / p ^ R + 1 : ℕ) : ℚ) ≤ 2 * ((N / p ^ R : ℕ) : ℚ) := by exact_mod_cast h2
    have h3Q : ((N / p ^ R : ℕ) : ℚ) * (p : ℚ) ^ R ≤ (N : ℚ) := by exact_mod_cast h3
    have h4Q : ((N / p ^ R : ℕ) : ℚ) ≤ (N : ℚ) / (p : ℚ) ^ R :=
      (le_div_iff₀ hpRQ).2 h3Q
    calc ((N / p ^ R + 1 : ℕ) : ℚ)
        ≤ 2 * ((N / p ^ R : ℕ) : ℚ) := h2Q
      _ ≤ 2 * ((N : ℚ) / (p : ℚ) ^ R) := by linarith
      _ = 2 * (N : ℚ) / (p : ℚ) ^ R := by ring
  have hBadM_Q : (BadM.card : ℚ) ≤ (BadV.card : ℚ) * ((N / p ^ R + 1 : ℕ) : ℚ) := by
    exact_mod_cast hBadM_le
  calc (BadM.card : ℚ)
      ≤ (BadV.card : ℚ) * ((N / p ^ R + 1 : ℕ) : ℚ) := hBadM_Q
    _ ≤ ((2 : ℚ) ^ K * (5 / 6 : ℚ) ^ R * (p : ℚ) ^ R) * (2 * (N : ℚ) / (p : ℚ) ^ R) :=
        mul_le_mul hBadV_Q hdiv_le (by positivity) (by positivity)
    _ = 2 * (N : ℚ) * (2 : ℚ) ^ K * (5 / 6 : ℚ) ^ R := by
        field_simp [hpRQ.ne']

end R1H2R4H3R2H1

open Finset R1H2R4H3R2H1
open scoped Classical

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2.H1 := by
  intro L hL
  let B : ℕ := Nat.log 2 (2 * L) + 1
  let d' : ℕ := 4 * (2 * L + 2)
  let d : ℕ := B * d'
  have hB1 : 1 ≤ B := by dsimp [B]; omega
  have hd2 : 2 ≤ d := by
    have : 2 ≤ d' := by dsimp [d']; omega
    exact le_trans this (Nat.le_mul_of_pos_left d' (by omega))
  let T : ℕ := 2 * L * (2 * L + 2)
  refine ⟨d, hd2, T, ?_⟩
  intro t ht
  let N : ℕ := 2 ^ (d * t)
  let R : ℕ := d' * t
  let K : ℕ := 2 * L * t
  let Pset : Finset ℕ := (Finset.Icc 1 (2 * L)).filter Nat.Prime
  let Bad := (range N).filter fun m =>
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 * L ∧
      (m + L).centralBinom.factorization p < ((m + L).descFactorial L).factorization p
  let BadP : ℕ → Finset ℕ := fun p =>
    (range N).filter fun m =>
      (m + L).centralBinom.factorization p < ((m + L).descFactorial L).factorization p
  have hBad_sub : Bad ⊆ Pset.biUnion BadP := by
    intro m hm
    obtain ⟨hmN, p, hp, hpL, hlt⟩ := mem_filter.1 hm
    refine mem_biUnion.2 ⟨p, ?_, mem_filter.2 ⟨hmN, hlt⟩⟩
    exact mem_filter.2 ⟨mem_Icc.2 ⟨hp.one_le, hpL⟩, hp⟩
  have hN_split : N = 2 ^ ((d - 2) * t) * 2 ^ (2 * t) := by
    dsimp only [N]
    rw [← pow_add]
    congr 1
    have : d = (d - 2) + 2 := by omega
    calc d * t = ((d - 2) + 2) * t := by rw [← this]
      _ = (d - 2) * t + 2 * t := by ring
  have hBadP_le : ∀ p ∈ Pset, (BadP p).card ≤ (2 * L + 2) * 2 ^ ((d - 2) * t) := by
    intro p hpP
    obtain ⟨hpIcc, hp⟩ := mem_filter.1 hpP
    have hpL : p ≤ 2 * L := (mem_Icc.1 hpIcc).2
    let BadA := (range L).biUnion fun j =>
      (range N).filter fun m => p ^ (2 * t) ∣ m + (1 + j)
    let BadB := (range N).filter fun m =>
      ((range R).filter fun r => p ≤ 2 * (((m + L) / p ^ r) % p)).card < K
    have hsub_AB : BadP p ⊆ BadA ∪ BadB := by
      intro m hm
      obtain ⟨hmN, hlt⟩ := mem_filter.1 hm
      by_cases hdiv : ∃ j ∈ range L, p ^ (2 * t) ∣ m + (1 + j)
      · obtain ⟨j, hj, hdj⟩ := hdiv
        exact mem_union_left _
          (mem_biUnion.2 ⟨j, hj, mem_filter.2 ⟨hmN, hdj⟩⟩)
      · push Not at hdiv
        refine mem_union_right _ (mem_filter.2 ⟨hmN, ?_⟩)
        have hdesc : ((m + L).descFactorial L).factorization p ≤ K := by
          rw [descFactorial_eq_prod L m,
              Nat.factorization_prod (fun j _ => by omega : ∀ j ∈ range L, m + 1 + j ≠ 0),
              Finsupp.finsetSum_apply]
          calc ∑ j ∈ range L, (m + 1 + j).factorization p
              ≤ ∑ _j ∈ range L, (2 * t) := by
                refine sum_le_sum fun j hj => ?_
                have hnd : ¬ p ^ (2 * t) ∣ m + 1 + j := by
                  simpa [add_assoc] using hdiv j hj
                have hnotle : ¬ 2 * t ≤ (m + 1 + j).factorization p := by
                  intro hle
                  exact hnd ((hp.pow_dvd_iff_le_factorization (by omega)).2 hle)
                omega
            _ = K := by simp [K]; ring
        have hcb := largeDigits_le_factorization_centralBinom hp R (m + L)
        omega
    have hBadA_card : BadA.card ≤ 2 * L * 2 ^ ((d - 2) * t) := by
      have hp2t : 2 ^ (2 * t) ≤ p ^ (2 * t) := Nat.pow_le_pow_left hp.two_le (2 * t)
      have hdiv_le : N / p ^ (2 * t) ≤ 2 ^ ((d - 2) * t) := by
        calc N / p ^ (2 * t)
            ≤ N / 2 ^ (2 * t) := Nat.div_le_div_left hp2t (by positivity)
          _ = 2 ^ ((d - 2) * t) := by
              rw [hN_split, Nat.mul_div_cancel _ (by positivity)]
      calc BadA.card
          ≤ ∑ j ∈ range L,
              ((range N).filter fun m => p ^ (2 * t) ∣ m + (1 + j)).card :=
            card_biUnion_le
        _ ≤ ∑ _j ∈ range L, (N / p ^ (2 * t) + 1) :=
            sum_le_sum fun j _ => card_range_filter_dvd_add N (p ^ (2 * t)) (1 + j)
              (pow_pos hp.pos _)
        _ = L * (N / p ^ (2 * t) + 1) := by simp
        _ ≤ L * (2 * 2 ^ ((d - 2) * t)) := by
            have h1 : 1 ≤ 2 ^ ((d - 2) * t) := Nat.one_le_pow _ _ (by decide)
            exact Nat.mul_le_mul_left L (by omega)
        _ = 2 * L * 2 ^ ((d - 2) * t) := by ring
    have hBadB_card : BadB.card ≤ 2 * 2 ^ ((d - 2) * t) := by
      have hp_lt_2B : p < 2 ^ B :=
        lt_of_le_of_lt hpL (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * L))
      have hpR : p ^ R ≤ N := by
        calc p ^ R ≤ (2 ^ B) ^ R := Nat.pow_le_pow_left hp_lt_2B.le R
          _ = 2 ^ (B * R) := (pow_mul 2 B R).symm
          _ = N := by dsimp only [N, d, R]; ring_nf
      have hQ := card_bad_digits_le hp L N R K hpR
      have h56 : (5 / 6 : ℚ) ^ R ≤ (1 / 2 : ℚ) ^ ((2 * L + 2) * t) := by
        have hstep : (5 / 6 : ℚ) ^ 4 ≤ 1 / 2 := by norm_num
        have hR : R = 4 * ((2 * L + 2) * t) := by dsimp only [R, d']; ring
        rw [hR, pow_mul]
        exact pow_le_pow_left₀ (by positivity) hstep _
      have hprod_le : (2 : ℚ) ^ K * (5 / 6 : ℚ) ^ R ≤ (1 / 2 : ℚ) ^ (2 * t) := by
        calc (2 : ℚ) ^ K * (5 / 6 : ℚ) ^ R
            ≤ (2 : ℚ) ^ K * (1 / 2 : ℚ) ^ ((2 * L + 2) * t) :=
              mul_le_mul_of_nonneg_left h56 (by positivity)
          _ = (2 : ℚ) ^ K * ((1 / 2 : ℚ) ^ K * (1 / 2 : ℚ) ^ (2 * t)) := by
              rw [← pow_add]; congr 2; dsimp only [K]; ring
          _ = ((2 : ℚ) ^ K * (1 / 2 : ℚ) ^ K) * (1 / 2 : ℚ) ^ (2 * t) := by ring
          _ = (1 / 2 : ℚ) ^ (2 * t) := by
              have : (2 : ℚ) ^ K * (1 / 2 : ℚ) ^ K = 1 := by rw [← mul_pow]; norm_num
              rw [this, one_mul]
      have hNQ : (N : ℚ) = (2 : ℚ) ^ ((d - 2) * t) * (2 : ℚ) ^ (2 * t) := by
        exact_mod_cast hN_split
      have hfinalQ : (BadB.card : ℚ) ≤ ((2 * 2 ^ ((d - 2) * t) : ℕ) : ℚ) := by
        calc (BadB.card : ℚ)
            ≤ 2 * (N : ℚ) * ((2 : ℚ) ^ K * (5 / 6 : ℚ) ^ R) := by simpa [mul_assoc] using hQ
          _ ≤ 2 * (N : ℚ) * (1 / 2 : ℚ) ^ (2 * t) :=
              mul_le_mul_of_nonneg_left hprod_le (by positivity)
          _ = 2 * (2 : ℚ) ^ ((d - 2) * t) * ((2 : ℚ) ^ (2 * t) * (1 / 2 : ℚ) ^ (2 * t)) := by
              rw [hNQ]; ring
          _ = 2 * (2 : ℚ) ^ ((d - 2) * t) := by
              have : (2 : ℚ) ^ (2 * t) * (1 / 2 : ℚ) ^ (2 * t) = 1 := by
                rw [← mul_pow]; norm_num
              rw [this, mul_one]
          _ = ((2 * 2 ^ ((d - 2) * t) : ℕ) : ℚ) := by push_cast; rfl
      exact_mod_cast hfinalQ
    calc (BadP p).card
        ≤ (BadA ∪ BadB).card := card_le_card hsub_AB
      _ ≤ BadA.card + BadB.card := card_union_le _ _
      _ ≤ 2 * L * 2 ^ ((d - 2) * t) + 2 * 2 ^ ((d - 2) * t) := Nat.add_le_add hBadA_card hBadB_card
      _ = (2 * L + 2) * 2 ^ ((d - 2) * t) := by ring
  have hPset_card : Pset.card ≤ 2 * L := by
    calc Pset.card ≤ (Finset.Icc 1 (2 * L)).card := card_le_card (filter_subset _ _)
      _ = 2 * L := by simp
  have hpow_merge : 2 ^ t * 2 ^ ((d - 2) * t) = 2 ^ ((d - 1) * t) := by
    rw [← pow_add]
    congr 1
    have : d - 1 = 1 + (d - 2) := by omega
    calc t + (d - 2) * t = (1 + (d - 2)) * t := by ring
      _ = (d - 1) * t := by rw [← this]
  calc Bad.card
      ≤ (Pset.biUnion BadP).card := card_le_card hBad_sub
    _ ≤ ∑ p ∈ Pset, (BadP p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ Pset, ((2 * L + 2) * 2 ^ ((d - 2) * t)) := sum_le_sum hBadP_le
    _ = Pset.card * ((2 * L + 2) * 2 ^ ((d - 2) * t)) := by simp
    _ ≤ (2 * L) * ((2 * L + 2) * 2 ^ ((d - 2) * t)) := Nat.mul_le_mul_right _ hPset_card
    _ = T * 2 ^ ((d - 2) * t) := by dsimp only [T]; ring
    _ ≤ 2 ^ t * 2 ^ ((d - 2) * t) :=
        Nat.mul_le_mul_right _ (ht.trans Nat.lt_two_pow_self.le)
    _ = 2 ^ ((d - 1) * t) := hpow_merge

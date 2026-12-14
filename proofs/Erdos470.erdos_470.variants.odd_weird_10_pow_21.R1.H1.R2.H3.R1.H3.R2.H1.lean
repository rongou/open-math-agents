import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H1
-- Credit: @dicksonsam

/-!
# Large power-of-three branch (`3 ^ 22 ∣ n`) for 8-prime odd primitive abundant numbers `< 10 ^ 21`
-/

open Finset ArithmeticFunction

namespace OMA.Erdos470R2H1

private def C_LO : ℕ := 31381059609
private def C_HI : ℕ := 31866355453

private def PList : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131]

/- ## Elementary sigma identities -/

private lemma sigma_three_power (k : ℕ) :
    2 * sigma 1 (3 ^ k) + 1 = 3 ^ (k + 1) := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  induction k with
  | zero => norm_num
  | succ k ih =>
    change 2 * (∑ i ∈ range (k + 1 + 1), (3 : ℕ) ^ i) + 1 = 3 ^ (k + 1 + 1)
    rw [Finset.sum_range_succ, pow_succ (3 : ℕ) (k + 1)]
    omega

private lemma sigma_prime_pow_one {p : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ 1) = p + 1 := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  omega

private lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

private lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [pow_zero, zero_add, pow_one, sigma_one_apply, Nat.divisors_one, sum_singleton,
      one_mul]
    have := hp.two_le
    omega
  | succ e ih =>
    rw [sigma_prime_pow_succ hp, add_mul, one_mul, mul_right_comm, pow_succ]
    have h1 : sigma 1 (p ^ e) * (p - 1) * p + p = p ^ (e + 1) * p := by
      have : (sigma 1 (p ^ e) * (p - 1) + 1) * p = p ^ (e + 1) * p := congrArg (· * p) ih
      linarith
    have := hp.two_le
    omega

private lemma sigma_prime_pow_mul_pred_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p ^ e * p := by
  have h := sigma_prime_pow_mul_pred_add_one hp e
  rw [pow_succ] at h
  omega

private lemma sigma_prime_pow_bound {p b e : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hbp : b ≤ p) :
    sigma 1 (p ^ e) * (b - 1) < p ^ e * b := by
  have hlt := sigma_prime_pow_mul_pred_lt hp e
  have h1 : (b - 1) * p ≤ b * (p - 1) := by
    have : (b - 1) * p + p = b * p := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ b)
      nlinarith
    have : b * (p - 1) + b = b * p := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ p)
      nlinarith
    omega
  have h2 : sigma 1 (p ^ e) * (b - 1) * p ≤ sigma 1 (p ^ e) * (p - 1) * b := by
    calc sigma 1 (p ^ e) * (b - 1) * p
        = sigma 1 (p ^ e) * ((b - 1) * p) := by ring
      _ ≤ sigma 1 (p ^ e) * (b * (p - 1)) := Nat.mul_le_mul_left _ h1
      _ = sigma 1 (p ^ e) * (p - 1) * b := by ring
  have h3 : sigma 1 (p ^ e) * (p - 1) * b < p ^ e * b * p := by
    have hbpos : 0 < b := by omega
    calc sigma 1 (p ^ e) * (p - 1) * b
        < p ^ e * p * b := Nat.mul_lt_mul_of_pos_right hlt hbpos
      _ = p ^ e * b * p := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt h2 h3)

private lemma two_dvd_sigma_prime_pow_odd {p e : ℕ} (hp : p.Prime)
    (hodd_p : Odd p) (hodd_e : Odd e) : 2 ∣ sigma 1 (p ^ e) := by
  rw [sigma_one_apply_prime_pow hp]
  rcases hodd_e with ⟨m, rfl⟩
  induction m with
  | zero =>
    change 2 ∣ ∑ i ∈ range 2, p ^ i
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    rcases hodd_p with ⟨r, rfl⟩
    exact ⟨r + 1, by omega⟩
  | succ m ih =>
    have hstep : ∑ i ∈ range (2 * (m + 1) + 1 + 1), p ^ i =
        (∑ i ∈ range (2 * m + 1 + 1), p ^ i) + p ^ (2 * m + 2) + p ^ (2 * m + 3) := by
      rw [show 2 * (m + 1) + 1 + 1 = (2 * m + 1 + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
    rw [hstep, add_assoc]
    apply dvd_add ih
    have h1 : Odd (p ^ (2 * m + 2)) := hodd_p.pow
    have h2 : Odd (p ^ (2 * m + 3)) := hodd_p.pow
    rcases h1 with ⟨r1, hr1⟩
    rcases h2 with ⟨r2, hr2⟩
    exact ⟨r1 + r2 + 1, by omega⟩

private lemma deficient_sigma {d : ℕ} (hd : d ≠ 0) (h : d.Deficient) :
    sigma 1 d < 2 * d := by
  have hn : d ∉ d.properDivisors := fun hm =>
    (lt_irrefl d) (Nat.mem_properDivisors.mp hm).2
  unfold Nat.Deficient at h
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hd, Finset.sum_insert hn]
  omega

/- ## Products over prime lists -/

private def powProd (e : ℕ → ℕ) : List ℕ → ℕ
  | [] => 1
  | p :: ps => p ^ e p * powProd e ps

private def sigProd (e : ℕ → ℕ) : List ℕ → ℕ
  | [] => 1
  | p :: ps => sigma 1 (p ^ e p) * sigProd e ps

private lemma powProd_pos {e : ℕ → ℕ} {l : List ℕ} (hp : ∀ p ∈ l, 0 < p) :
    0 < powProd e l := by
  induction l with
  | nil => simp [powProd]
  | cons p ps ih =>
    simp only [powProd]
    exact Nat.mul_pos (Nat.pow_pos (hp p (by simp))) (ih fun q hq => hp q (by simp [hq]))

private lemma coprime_powProd {a : ℕ} {e : ℕ → ℕ} {l : List ℕ}
    (h : ∀ p ∈ l, Nat.Coprime a p) : Nat.Coprime a (powProd e l) := by
  induction l with
  | nil => simp [powProd]
  | cons p ps ih =>
    simp only [powProd]
    exact ((h p (by simp)).pow_right (e p)).mul_right (ih fun q hq => h q (by simp [hq]))

private lemma sigma_powProd {e : ℕ → ℕ} {l : List ℕ}
    (hnd : l.Nodup) (hp : ∀ p ∈ l, p.Prime) :
    sigma 1 (powProd e l) = sigProd e l := by
  induction l with
  | nil => simp [powProd, sigProd, isMultiplicative_sigma.map_one]
  | cons p ps ih =>
    simp only [List.nodup_cons] at hnd
    have hpp : p.Prime := hp p (by simp)
    have hps : ∀ q ∈ ps, q.Prime := fun q hq => hp q (by simp [hq])
    have hcop : Nat.Coprime (p ^ e p) (powProd e ps) := by
      apply Nat.Coprime.pow_left
      apply coprime_powProd
      intro q hq
      have hne : p ≠ q := fun he => hnd.1 (he ▸ hq)
      exact (Nat.coprime_primes hpp (hps q hq)).mpr hne
    simp only [powProd, sigProd]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, ih hnd.2 hps]

private lemma powProd_eq_finset_prod {e : ℕ → ℕ} {l : List ℕ} (hnd : l.Nodup) :
    powProd e l = ∏ p ∈ l.toFinset, p ^ e p := by
  induction l with
  | nil => simp [powProd]
  | cons p ps ih =>
    simp only [List.nodup_cons] at hnd
    rw [powProd, List.toFinset_cons, Finset.prod_insert (by simp [hnd.1]), ih hnd.2]

private lemma powProd_sublist_sq_dvd {e : ℕ → ℕ} {s l : List ℕ}
    (hsub : s.Sublist l) (he : ∀ p ∈ s, 2 ≤ e p) :
    s.prod ^ 2 ∣ powProd e l := by
  induction hsub with
  | slnil => simp [powProd]
  | cons a _ ih =>
    simp only [powProd]
    exact dvd_mul_of_dvd_right (ih he) _
  | cons_cons a _ ih =>
    simp only [List.prod_cons, powProd, mul_pow]
    have ha : 2 ≤ e a := he a (by simp)
    have h1 : a ^ 2 ∣ a ^ e a := pow_dvd_pow a ha
    have h2 := ih (fun q hq => he q (by simp [hq]))
    exact mul_dvd_mul h1 h2

private lemma sigProd_sublist_dvd {e : ℕ → ℕ} {s l : List ℕ}
    (hsub : s.Sublist l) : sigProd e s ∣ sigProd e l := by
  induction hsub with
  | slnil => simp [sigProd]
  | cons a _ ih =>
    simp only [sigProd]
    exact dvd_mul_of_dvd_right ih _
  | cons_cons a _ ih =>
    simp only [sigProd]
    exact mul_dvd_mul_left _ ih

private lemma five_le_powProd {e : ℕ → ℕ} {l : List ℕ}
    (hne : l ≠ []) (h5 : ∀ p ∈ l, 5 ≤ p) (he : ∀ p ∈ l, 1 ≤ e p) :
    5 ≤ powProd e l := by
  cases l with
  | nil => contradiction
  | cons p ps =>
    simp only [powProd]
    have hp5 : 5 ≤ p := h5 p (by simp)
    have hep : 1 ≤ e p := he p (by simp)
    have hpe : 5 ≤ p ^ e p := le_trans hp5 (Nat.le_self_pow (by omega) p)
    have hrest : 1 ≤ powProd e ps := powProd_pos (fun q hq => by have := h5 q (by simp [hq]); omega)
    calc 5 = 5 * 1 := (mul_one 5).symm
      _ ≤ p ^ e p * powProd e ps := Nat.mul_le_mul hpe hrest

/- ## Four divides sigma(c) -/

private lemma odd_increasing_six {s : List ℕ} (hs : s.Pairwise (· < ·))
    (hodd : ∀ p ∈ s, Odd p ∧ 5 ≤ p) (hlen : 6 ≤ s.length) :
    675675 ≤ s.prod := by
  match s with
  | p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: rest =>
    simp only [List.pairwise_cons] at hs
    have h01 : p0 < p1 := hs.1 p1 (by simp)
    have h12 : p1 < p2 := hs.2.1 p2 (by simp)
    have h23 : p2 < p3 := hs.2.2.1 p3 (by simp)
    have h34 : p3 < p4 := hs.2.2.2.1 p4 (by simp)
    have h45 : p4 < p5 := hs.2.2.2.2.1 p5 (by simp)
    have ho0 := hodd p0 (by simp)
    have ho1 := hodd p1 (by simp)
    have ho2 := hodd p2 (by simp)
    have ho3 := hodd p3 (by simp)
    have ho4 := hodd p4 (by simp)
    have ho5 := hodd p5 (by simp)
    rcases ho0.1 with ⟨k0, hk0⟩
    rcases ho1.1 with ⟨k1, hk1⟩
    rcases ho2.1 with ⟨k2, hk2⟩
    rcases ho3.1 with ⟨k3, hk3⟩
    rcases ho4.1 with ⟨k4, hk4⟩
    rcases ho5.1 with ⟨k5, hk5⟩
    have hb0 : 5 ≤ p0 := ho0.2
    have hb1 : 7 ≤ p1 := by omega
    have hb2 : 9 ≤ p2 := by omega
    have hb3 : 11 ≤ p3 := by omega
    have hb4 : 13 ≤ p4 := by omega
    have hb5 : 15 ≤ p5 := by omega
    have hrest : 1 ≤ rest.prod := by
      have : ∀ q ∈ rest, 1 ≤ q := fun q hq => by have := (hodd q (by simp [hq])).2; omega
      clear * - this
      induction rest with
      | nil => simp
      | cons x xs ih =>
        rw [List.prod_cons]
        exact Nat.mul_pos (this x (by simp)) (ih fun y hy => this y (by simp [hy]))
    simp only [List.prod_cons]
    have hmul : 675675 ≤ p0 * (p1 * (p2 * (p3 * (p4 * p5)))) := by
      have h54 : 13 * 15 ≤ p4 * p5 := Nat.mul_le_mul hb4 hb5
      have h345 : 11 * (13 * 15) ≤ p3 * (p4 * p5) := Nat.mul_le_mul hb3 h54
      have h2345 : 9 * (11 * (13 * 15)) ≤ p2 * (p3 * (p4 * p5)) := Nat.mul_le_mul hb2 h345
      have h12345 : 7 * (9 * (11 * (13 * 15))) ≤ p1 * (p2 * (p3 * (p4 * p5))) :=
        Nat.mul_le_mul hb1 h2345
      have h012345 : 5 * (7 * (9 * (11 * (13 * 15)))) ≤ p0 * (p1 * (p2 * (p3 * (p4 * p5)))) :=
        Nat.mul_le_mul hb0 h12345
      omega
    calc 675675 = 675675 * 1 := (mul_one _).symm
      _ ≤ p0 * (p1 * (p2 * (p3 * (p4 * p5)))) * rest.prod := Nat.mul_le_mul hmul hrest
      _ = p0 * (p1 * (p2 * (p3 * (p4 * (p5 * rest.prod))))) := by ring

private lemma filter_odd_even_length (l : List ℕ) (e : ℕ → ℕ) :
    (l.filter (fun p => decide (Odd (e p)))).length +
    (l.filter (fun p => !decide (Odd (e p)))).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases h : Odd (e x)
    · simp [h]
      omega
    · simp [h]
      omega

private lemma four_dvd_sigma_c {c : ℕ} {l : List ℕ}
    (hc_pos : 0 < c) (hc_hi : c ≤ C_HI)
    (hlen : l.length = 7) (hpw : l.Pairwise (· < ·))
    (hp : ∀ p ∈ l, p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 1 ≤ c.factorization p)
    (hpow : powProd c.factorization l = c)
    (hsig : sigProd c.factorization l = sigma 1 c) :
    4 ∣ sigma 1 c := by
  let l_odd := l.filter (fun p => decide (Odd (c.factorization p)))
  let l_even := l.filter (fun p => !decide (Odd (c.factorization p)))
  have hsum : l_odd.length + l_even.length = l.length := filter_odd_even_length l c.factorization
  have hodd_ge2 : 2 ≤ l_odd.length := by
    by_contra hlt
    have heven_ge6 : 6 ≤ l_even.length := by omega
    have hsub : l_even.Sublist l := List.filter_sublist
    have hpw_e : l_even.Pairwise (· < ·) := hpw.sublist hsub
    have hodd_e : ∀ p ∈ l_even, Odd p ∧ 5 ≤ p := fun p hpm => by
      have hm := hsub.subset hpm
      exact ⟨(hp p hm).2.1, (hp p hm).2.2.1⟩
    have he2 : ∀ p ∈ l_even, 2 ≤ c.factorization p := fun p hpm => by
      have hm := List.mem_filter.mp hpm
      have hge1 := (hp p hm.1).2.2.2
      have hnotodd : ¬ Odd (c.factorization p) := by simpa using hm.2
      have heven : Even (c.factorization p) := Nat.not_odd_iff_even.mp hnotodd
      rcases heven with ⟨r, hr⟩
      omega
    have hprod_ge := odd_increasing_six hpw_e hodd_e heven_ge6
    have hdvd : l_even.prod ^ 2 ∣ c := by
      rw [← hpow]
      exact powProd_sublist_sq_dvd hsub he2
    have hle : l_even.prod ^ 2 ≤ c := Nat.le_of_dvd hc_pos hdvd
    have hsq : 675675 ^ 2 ≤ l_even.prod ^ 2 := Nat.pow_le_pow_left hprod_ge 2
    unfold C_HI at hc_hi
    omega
  match hl : l_odd with
  | [] => simp at hodd_ge2
  | [_] => simp at hodd_ge2
  | p :: q :: rest =>
    have hsub1 : l_odd.Sublist l := List.filter_sublist
    rw [hl] at hsub1
    have hsub2 : ([p, q] : List ℕ).Sublist (p :: q :: rest) := by
      refine List.Sublist.cons_cons p (List.Sublist.cons_cons q (List.nil_sublist rest))
    have hsub : ([p, q] : List ℕ).Sublist l := hsub2.trans hsub1
    have hp_mem : p ∈ l_odd := by rw [hl]; simp
    have hq_mem : q ∈ l_odd := by rw [hl]; simp
    have hp_f := List.mem_filter.mp hp_mem
    have hq_f := List.mem_filter.mp hq_mem
    have hdp : 2 ∣ sigma 1 (p ^ c.factorization p) :=
      two_dvd_sigma_prime_pow_odd (hp p hp_f.1).1 (hp p hp_f.1).2.1 (by simpa using hp_f.2)
    have hdq : 2 ∣ sigma 1 (q ^ c.factorization q) :=
      two_dvd_sigma_prime_pow_odd (hp q hq_f.1).1 (hp q hq_f.1).2.1 (by simpa using hq_f.2)
    have hdvd_sig : sigProd c.factorization [p, q] ∣ sigma 1 c := by
      rw [← hsig]
      exact sigProd_sublist_dvd hsub
    simp only [sigProd, mul_one] at hdvd_sig
    exact (mul_dvd_mul hdp hdq).trans hdvd_sig

/- ## Complete prime list and domination bounds -/

private def noPrimeBetween (a b : ℕ) : Bool :=
  (List.range (b - a - 1)).all (fun i => !decide (Nat.Prime (a + 1 + i)))

private def isCompleteBool : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && noPrimeBetween a b && isCompleteBool (b :: rest)

private def IsComplete : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ (∀ q : ℕ, q.Prime → a < q → b ≤ q) ∧ IsComplete (b :: rest)

private lemma noPrimeBetween_sound {a b : ℕ} (h : noPrimeBetween a b = true)
    (hab : a < b) : ∀ q : ℕ, q.Prime → a < q → b ≤ q := by
  intro q hqp haq
  by_contra hlt
  push Not at hlt
  have hmem : q - a - 1 ∈ List.range (b - a - 1) := by
    rw [List.mem_range]
    omega
  have hall := List.all_eq_true.mp h (q - a - 1) hmem
  have heq : a + 1 + (q - a - 1) = q := by omega
  rw [heq] at hall
  simp [hqp] at hall

private lemma isCompleteBool_sound {l : List ℕ} (h : isCompleteBool l = true) :
    IsComplete l := by
  match l with
  | [] => trivial
  | [_] => trivial
  | a :: b :: rest =>
    simp only [isCompleteBool, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, noPrimeBetween_sound h.1.2 h.1.1, isCompleteBool_sound h.2⟩

private lemma PList_complete : IsComplete PList :=
  isCompleteBool_sound (by decide)

private lemma PList_ge_two : ∀ x ∈ PList, 2 ≤ x := by decide

/- ## Computable branch-and-bound checker -/

private def hasLen : ℕ → List ℕ → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | k + 1, _ :: xs => hasLen k xs

private def prodTake : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | _ + 1, [] => 1
  | k + 1, x :: xs => x * prodTake k xs

private def predProdTake : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | _ + 1, [] => 1
  | k + 1, x :: xs => (x - 1) * predProdTake k xs

private def checkLeaf (q0 M sig : ℕ) : Bool :=
  if !(C_HI < M * q0 * q0) then false
  else if !(3 * sig < 4 * M) then false
  else if 3 * sig < 4 then true
  else
    let denom := 4 * M - 3 * sig
    let num := 3 * sig - 4
    if num % denom != 0 then true
    else
      let p := num / denom
      !(q0 ≤ p && C_LO ≤ M * p && M * p ≤ C_HI)

private def checkPowers (next : ℕ → ℕ → Bool) (remMin M sig p : ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe, spe =>
    if C_HI < M * pe * remMin then true
    else
      let M2 := M * pe
      let sig2 := sig * spe
      if 4 * M2 ≤ 3 * sig2 then true
      else next M2 sig2 && checkPowers next remMin M sig p fuel (pe * p) (spe * p + 1)

private def checkList (next : List ℕ → ℕ → ℕ → Bool) (rem : ℕ) :
    List ℕ → ℕ → ℕ → Bool
  | [], _, _ => false
  | p :: rest, M, sig =>
    if !hasLen (rem + 2) (p :: rest) then false
    else
      let pr := prodTake (rem + 2) (p :: rest)
      if C_HI < M * pr then true
      else
        let ppr := predProdTake (rem + 2) (p :: rest)
        if 3 * sig * pr ≤ 4 * M * ppr then true
        else
          let remMin := prodTake (rem + 1) rest
          checkPowers (next rest) remMin M sig p 15 p (p + 1) &&
            checkList next rem rest M sig

private def checkRem : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, [], _, _ => false
  | 1, q0 :: _, M, sig => checkLeaf q0 M sig
  | rem + 2, ps, M, sig => checkList (checkRem (rem + 1)) rem ps M sig

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma checkRem_ok : checkRem 7 PList 1 1 = true := by decide

/- ## Soundness of the computable checker -/

private lemma dom_bounds {e : ℕ → ℕ} :
    ∀ (suff qs : List ℕ),
      suff ≠ [] →
      suff.Pairwise (· < ·) →
      (∀ p ∈ suff, p.Prime ∧ 1 ≤ e p) →
      IsComplete qs →
      (∀ x ∈ qs, 2 ≤ x) →
      hasLen suff.length qs = true →
      (∀ q0 p0, qs.head? = some q0 → suff.head? = some p0 → q0 ≤ p0) →
      prodTake suff.length qs ≤ powProd e suff ∧
      sigProd e suff * predProdTake suff.length qs <
        powProd e suff * prodTake suff.length qs := by
  intro suff
  induction suff with
  | nil => intro _ hne; exact absurd rfl hne
  | cons p0 prest ih =>
    intro qs _ hpw hp hcomp hge2 hlen hhead
    cases qs with
    | nil => simp [hasLen] at hlen
    | cons q0 qrest =>
      have hq0p0 : q0 ≤ p0 := hhead q0 p0 rfl rfl
      have hq0_ge2 : 2 ≤ q0 := hge2 q0 (by simp)
      have hp0_pr : p0.Prime := (hp p0 (by simp)).1
      have hep0 : 1 ≤ e p0 := (hp p0 (by simp)).2
      have hpow0 : q0 ≤ p0 ^ e p0 := le_trans hq0p0 (Nat.le_self_pow (by omega) p0)
      have hsig0 : sigma 1 (p0 ^ e p0) * (q0 - 1) < p0 ^ e p0 * q0 :=
        sigma_prime_pow_bound hp0_pr hq0_ge2 hq0p0
      cases prest with
      | nil =>
        simp only [List.length_singleton, prodTake, predProdTake, powProd, sigProd, mul_one]
        exact ⟨hpow0, hsig0⟩
      | cons p1 prest' =>
        cases qrest with
        | nil => simp [hasLen] at hlen
        | cons q1 qrest' =>
          simp only [IsComplete] at hcomp
          rw [List.pairwise_cons] at hpw
          have hp01 : p0 < p1 := hpw.1 p1 (by simp)
          have hp1_pr : p1.Prime := (hp p1 (by simp)).1
          have hq1p1 : q1 ≤ p1 := hcomp.2.1 p1 hp1_pr (lt_of_le_of_lt hq0p0 hp01)
          have hsub := ih (q1 :: qrest') (by simp) hpw.2
            (fun r hr => hp r (by simp [hr])) hcomp.2.2
            (fun x hx => hge2 x (by simp [hx]))
            (by simpa [hasLen] using hlen)
            (fun a b ha hb => by
              simp only [List.head?_cons, Option.some.injEq] at ha hb
              subst ha; subst hb; exact hq1p1)
          simp only [List.length_cons, prodTake, predProdTake, powProd, sigProd]
          constructor
          · exact Nat.mul_le_mul hpow0 hsub.1
          · have hpos1 : 0 < powProd e (p1 :: prest') * prodTake (prest'.length + 1) (q1 :: qrest') :=
              lt_of_le_of_lt (Nat.zero_le _) hsub.2
            have hpos2 : 0 < sigma 1 (p0 ^ e p0) * (q0 - 1) := by
              have hspos : 0 < sigma 1 (p0 ^ e p0) := by
                rw [sigma_one_apply_prime_pow hp0_pr]
                exact Finset.sum_pos (fun i _ => Nat.pow_pos hp0_pr.pos) (by simp)
              exact Nat.mul_pos hspos (by omega)
            calc (sigma 1 (p0 ^ e p0) * sigProd e (p1 :: prest')) *
                  ((q0 - 1) * predProdTake (prest'.length + 1) (q1 :: qrest'))
                = (sigma 1 (p0 ^ e p0) * (q0 - 1)) *
                  (sigProd e (p1 :: prest') * predProdTake (prest'.length + 1) (q1 :: qrest')) := by ring
              _ < (sigma 1 (p0 ^ e p0) * (q0 - 1)) *
                  (powProd e (p1 :: prest') * prodTake (prest'.length + 1) (q1 :: qrest')) :=
                Nat.mul_lt_mul_of_pos_left hsub.2 hpos2
              _ < (p0 ^ e p0 * q0) *
                  (powProd e (p1 :: prest') * prodTake (prest'.length + 1) (q1 :: qrest')) :=
                Nat.mul_lt_mul_of_pos_right hsig0 hpos1
              _ = (p0 ^ e p0 * powProd e (p1 :: prest')) *
                  (q0 * prodTake (prest'.length + 1) (q1 :: qrest')) := by ring

private lemma ratio_mono_prime_pow {p M sig : ℕ} (hp : p.Prime) :
    ∀ d e : ℕ, 4 * (M * p ^ e) ≤ 3 * (sig * sigma 1 (p ^ e)) →
      4 * (M * p ^ (e + d)) ≤ 3 * (sig * sigma 1 (p ^ (e + d))) := by
  intro d
  induction d with
  | zero => intro e h; simpa using h
  | succ d ih =>
    intro e h
    have hprev := ih e h
    rw [show e + (d + 1) = (e + d) + 1 by omega, sigma_prime_pow_succ hp, pow_succ]
    calc 4 * (M * (p ^ (e + d) * p))
        = 4 * (M * p ^ (e + d)) * p := by ring
      _ ≤ 3 * (sig * sigma 1 (p ^ (e + d))) * p := Nat.mul_le_mul_right p hprev
      _ ≤ 3 * (sig * (sigma 1 (p ^ (e + d)) * p + 1)) := by
          have : 3 * (sig * (sigma 1 (p ^ (e + d)) * p + 1)) =
              3 * (sig * sigma 1 (p ^ (e + d))) * p + 3 * sig := by ring
          omega

private lemma checkLeaf_sound {q0 M sig c p ep : ℕ}
    (hchk : checkLeaf q0 M sig = true)
    (hp : p.Prime) (hep : 1 ≤ ep) (hq0p : q0 ≤ p)
    (hc : c = M * p ^ ep) (hsig : sigma 1 c = sig * sigma 1 (p ^ ep))
    (heq : 3 * sigma 1 c = 4 * c + 4)
    (hlo : C_LO ≤ c) (hhi : c ≤ C_HI) : False := by
  unfold checkLeaf at hchk
  split at hchk
  · simp at hchk
  rename_i hsq
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hsq
  split at hchk
  · simp at hchk
  rename_i hlt
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hlt
  have he1 : ep = 1 := by
    by_contra hne
    have hge2 : 2 ≤ ep := by omega
    have hpow : q0 * q0 ≤ p ^ ep := by
      calc q0 * q0 = q0 ^ 2 := (sq q0).symm
        _ ≤ p ^ 2 := Nat.pow_le_pow_left hq0p 2
        _ ≤ p ^ ep := Nat.pow_le_pow_right hp.pos hge2
    have hle : M * q0 * q0 ≤ c := by
      rw [hc, mul_assoc]
      exact Nat.mul_le_mul_left M hpow
    omega
  subst he1
  rw [pow_one] at hc
  rw [sigma_prime_pow_one hp] at hsig
  rw [hsig, hc] at heq
  have hge4 : 4 ≤ 3 * sig := by
    have : 3 * sig * p + 3 * sig = 4 * M * p + 4 := by linarith
    have : 4 * M * p + 4 ≤ 3 * sig * p + 3 * sig := by omega
    have hlt_p : 3 * sig * p < 4 * M * p := Nat.mul_lt_mul_of_pos_right hlt hp.pos
    omega
  split at hchk
  · omega
  rename_i hnotlt
  dsimp only at hchk
  have hmul : p * (4 * M - 3 * sig) = 3 * sig - 4 := by
    have h1 : 3 * sig * p + 3 * sig = 4 * M * p + 4 := by linarith
    have h2 : p * (4 * M - 3 * sig) + p * (3 * sig) = p * (4 * M) := by
      rw [← mul_add, Nat.sub_add_cancel (by omega)]
    have h3 : (3 * sig - 4) + 4 = 3 * sig := Nat.sub_add_cancel hge4
    nlinarith only [h1, h2, h3]
  have hdvd : (4 * M - 3 * sig) ∣ (3 * sig - 4) := ⟨p, by linarith [hmul]⟩
  have hmod : (3 * sig - 4) % (4 * M - 3 * sig) = 0 := Nat.mod_eq_zero_of_dvd hdvd
  split at hchk
  · rename_i hne0
    simp [hmod] at hne0
  have hp_eq : (3 * sig - 4) / (4 * M - 3 * sig) = p := by
    rw [← hmul, Nat.mul_div_cancel _ (by omega)]
  simp only [hp_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hchk
  rcases hchk with (h1 | h2) | h3
  · exact h1 hq0p
  · rw [← hc] at h2; exact h2 hlo
  · rw [← hc] at h3; exact h3 hhi

private lemma checkPowers_sound {next : ℕ → ℕ → Bool} {remMin M sig p e : ℕ}
    (hp : p.Prime)
    (hnext : next (M * p ^ e) (sig * sigma 1 (p ^ e)) = true → False) :
    ∀ (fuel e0 : ℕ),
      checkPowers next remMin M sig p fuel (p ^ e0) (sigma 1 (p ^ e0)) = true →
      e0 ≤ e →
      M * p ^ e * remMin ≤ C_HI →
      3 * (sig * sigma 1 (p ^ e)) < 4 * (M * p ^ e) → False := by
  intro fuel
  induction fuel with
  | zero => intro _ hchk; simp [checkPowers] at hchk
  | succ fuel ih =>
    intro e0 hchk he0 hbound hrat
    unfold checkPowers at hchk
    split at hchk
    · rename_i hbig
      have hpe : p ^ e0 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he0
      have hmul : M * p ^ e0 * remMin ≤ M * p ^ e * remMin :=
        Nat.mul_le_mul_right remMin (Nat.mul_le_mul_left M hpe)
      omega
    dsimp only at hchk
    split at hchk
    · rename_i hrat0
      have hmono := ratio_mono_prime_pow hp (e - e0) e0 hrat0
      rw [Nat.add_sub_of_le he0] at hmono
      omega
    simp only [Bool.and_eq_true] at hchk
    by_cases heq : e = e0
    · subst heq
      exact hnext hchk.1
    · have hge : e0 + 1 ≤ e := by omega
      have hrec : checkPowers next remMin M sig p fuel
          (p ^ (e0 + 1)) (sigma 1 (p ^ (e0 + 1))) = true := by
        rw [sigma_prime_pow_succ hp, pow_succ]
        exact hchk.2
      exact ih (e0 + 1) hrec hge hbound hrat

private lemma checkRem_sound {c : ℕ} {e : ℕ → ℕ}
    (heq : 3 * sigma 1 c = 4 * c + 4)
    (hlo : C_LO ≤ c) (hhi : c ≤ C_HI)
    (hproper : ∀ d : ℕ, d ∣ c → 5 * d ≤ c → 3 * sigma 1 d < 4 * d) :
    ∀ (rem : ℕ) (qs : List ℕ) (M sig : ℕ) (suff : List ℕ),
      checkRem rem qs M sig = true →
      suff.length = rem →
      suff.Pairwise (· < ·) →
      (∀ p ∈ suff, p.Prime ∧ 5 ≤ p ∧ 1 ≤ e p) →
      IsComplete qs →
      (∀ x ∈ qs, 2 ≤ x) →
      (∀ q0 p0, qs.head? = some q0 → suff.head? = some p0 → q0 ≤ p0) →
      c = M * powProd e suff →
      sigma 1 c = sig * sigProd e suff →
      sig = sigma 1 M →
      (∀ p ∈ suff, Nat.Coprime p M) →
      False := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ hchk; simp [checkRem] at hchk
  | succ rem ih =>
    cases rem with
    | zero =>
      intro qs M sig suff hchk hlen hpw hp hcomp hge2 hhead hc hsig hsigM hcop
      cases qs with
      | nil => simp [checkRem] at hchk
      | cons q0 qrest =>
        match suff with
        | [p] =>
          simp only [checkRem] at hchk
          have hq0p : q0 ≤ p := hhead q0 p rfl rfl
          simp only [powProd, sigProd, mul_one] at hc hsig
          exact checkLeaf_sound hchk (hp p (by simp)).1 (hp p (by simp)).2.2 hq0p hc hsig heq hlo hhi
        | [] => simp at hlen
        | _ :: _ :: _ => simp at hlen
    | succ rem =>
      intro qs M sig suff hchk hlen hpw hp hcomp hge2 hhead hc hsig hsigM hcop
      simp only [checkRem] at hchk
      induction qs with
      | nil => simp [checkList] at hchk
      | cons q0 qrest ihq =>
        unfold checkList at hchk
        split at hchk
        · simp at hchk
        rename_i hhas
        have hhas' : hasLen (rem + 2) (q0 :: qrest) = true := by
          cases h : hasLen (rem + 2) (q0 :: qrest) <;> simp_all
        have hne : suff ≠ [] := by intro h; rw [h] at hlen; simp at hlen
        have hdom := dom_bounds suff (q0 :: qrest) hne hpw
          (fun p hm => ⟨(hp p hm).1, (hp p hm).2.2⟩) hcomp hge2
          (by rw [hlen]; exact hhas') hhead
        rw [hlen] at hdom
        by_cases hbig : C_HI < M * prodTake (rem + 2) (q0 :: qrest)
        · have hle : M * prodTake (rem + 2) (q0 :: qrest) ≤ c := by
            rw [hc]; exact Nat.mul_le_mul_left M hdom.1
          omega
        simp only [hbig, ↓reduceIte] at hchk
        by_cases hrat : 3 * sig * prodTake (rem + 2) (q0 :: qrest) ≤
            4 * M * predProdTake (rem + 2) (q0 :: qrest)
        · have hMpos : 0 < M := by
            by_contra h0
            have hM0 : M = 0 := by omega
            rw [hM0, zero_mul] at hc
            unfold C_LO at hlo
            omega
          have hsig_pos : 0 < sig := by
            rw [hsigM]
            rw [sigma_one_apply]
            exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd)
              ⟨1, Nat.one_mem_divisors.mpr hMpos.ne'⟩
          have h1 : 3 * (sig * sigProd e suff) * predProdTake (rem + 2) (q0 :: qrest) <
              3 * sig * (powProd e suff * prodTake (rem + 2) (q0 :: qrest)) := by
            calc 3 * (sig * sigProd e suff) * predProdTake (rem + 2) (q0 :: qrest)
                = (3 * sig) * (sigProd e suff * predProdTake (rem + 2) (q0 :: qrest)) := by ring
              _ < (3 * sig) * (powProd e suff * prodTake (rem + 2) (q0 :: qrest)) :=
                Nat.mul_lt_mul_of_pos_left hdom.2 (by omega)
          have h2 : 3 * sig * (powProd e suff * prodTake (rem + 2) (q0 :: qrest)) ≤
              4 * (M * powProd e suff) * predProdTake (rem + 2) (q0 :: qrest) := by
            calc 3 * sig * (powProd e suff * prodTake (rem + 2) (q0 :: qrest))
                = (3 * sig * prodTake (rem + 2) (q0 :: qrest)) * powProd e suff := by ring
              _ ≤ (4 * M * predProdTake (rem + 2) (q0 :: qrest)) * powProd e suff :=
                Nat.mul_le_mul_right _ hrat
              _ = 4 * (M * powProd e suff) * predProdTake (rem + 2) (q0 :: qrest) := by ring
          have hlt3 : 3 * sigma 1 c * predProdTake (rem + 2) (q0 :: qrest) <
              4 * c * predProdTake (rem + 2) (q0 :: qrest) := by
            rw [hsig, hc]
            exact lt_of_lt_of_le h1 h2
          have hlt4 : 3 * sigma 1 c < 4 * c := Nat.lt_of_mul_lt_mul_right hlt3
          omega
        simp only [hrat, ↓reduceIte, Bool.and_eq_true] at hchk
        cases suff with
        | nil => simp at hlen
        | cons p0 prest =>
          have hq0p0 : q0 ≤ p0 := hhead q0 p0 rfl rfl
          have hprest_len : prest.length = rem + 1 := by simpa using hlen
          have hprest_ne : prest ≠ [] := by intro h; rw [h] at hprest_len; simp at hprest_len
          cases qrest with
          | nil => simp [hasLen] at hhas'
          | cons q1 qrest' =>
            simp only [IsComplete] at hcomp
            by_cases hp0eq : p0 = q0
            · subst hp0eq
              simp only [List.pairwise_cons] at hpw
              have hq1_head : ∀ a b, (q1 :: qrest').head? = some a → prest.head? = some b → a ≤ b := by
                intro a b ha hb
                simp only [List.head?_cons, Option.some.injEq] at ha
                subst ha
                cases prest with
                | nil => simp at hb
                | cons p1 prest' =>
                  simp only [List.head?_cons, Option.some.injEq] at hb
                  subst hb
                  exact hcomp.2.1 p1 (hp p1 (by simp)).1 (hpw.1 p1 (by simp))
              have hdom_rest := dom_bounds prest (q1 :: qrest') hprest_ne hpw.2
                (fun r hr => ⟨(hp r (by simp [hr])).1, (hp r (by simp [hr])).2.2⟩)
                hcomp.2.2 (fun x hx => hge2 x (by simp [hx]))
                (by rw [hprest_len]; simpa [hasLen] using hhas') hq1_head
              rw [hprest_len] at hdom_rest
              have hc_split : c = M * p0 ^ e p0 * powProd e prest := by
                simpa [powProd, mul_assoc] using hc
              have hbound_e : M * p0 ^ e p0 * prodTake (rem + 1) (q1 :: qrest') ≤ C_HI := by
                calc M * p0 ^ e p0 * prodTake (rem + 1) (q1 :: qrest')
                    ≤ M * p0 ^ e p0 * powProd e prest := Nat.mul_le_mul_left _ hdom_rest.1
                  _ = c := hc_split.symm
                  _ ≤ C_HI := hhi
              have hM2_dvd : M * p0 ^ e p0 ∣ c := ⟨powProd e prest, hc_split⟩
              have h5_rest : 5 ≤ powProd e prest :=
                five_le_powProd hprest_ne (fun r hr => (hp r (by simp [hr])).2.1)
                  (fun r hr => (hp r (by simp [hr])).2.2)
              have h5M2 : 5 * (M * p0 ^ e p0) ≤ c := by
                rw [hc_split, mul_comm 5]
                exact Nat.mul_le_mul_left _ h5_rest
              have hcop_p0M : Nat.Coprime (p0 ^ e p0) M := (hcop p0 (by simp)).pow_left (e p0)
              have hsigM2 : sigma 1 (M * p0 ^ e p0) = sig * sigma 1 (p0 ^ e p0) := by
                rw [isMultiplicative_sigma.map_mul_of_coprime hcop_p0M.symm, hsigM]
              have hrat_e : 3 * (sig * sigma 1 (p0 ^ e p0)) < 4 * (M * p0 ^ e p0) := by
                rw [← hsigM2]
                exact hproper _ hM2_dvd h5M2
              have hchk_p : checkPowers (checkRem (rem + 1) (q1 :: qrest'))
                  (prodTake (rem + 1) (q1 :: qrest')) M sig p0 15
                  (p0 ^ 1) (sigma 1 (p0 ^ 1)) = true := by
                rw [sigma_prime_pow_one (hp p0 (by simp)).1, pow_one]
                exact hchk.1
              refine checkPowers_sound (hp p0 (by simp)).1 ?_ 15 1 hchk_p
                (hp p0 (by simp)).2.2 hbound_e hrat_e
              intro hnext_ok
              have hsig_split : sigma 1 c = (sig * sigma 1 (p0 ^ e p0)) * sigProd e prest := by
                simpa [sigProd, mul_assoc] using hsig
              have hcop_next : ∀ r ∈ prest, Nat.Coprime r (M * p0 ^ e p0) := by
                intro r hr
                apply Nat.Coprime.mul_right (hcop r (by simp [hr]))
                apply Nat.Coprime.pow_right
                have hlt_r : p0 < r := hpw.1 r hr
                exact (Nat.coprime_primes (hp r (by simp [hr])).1 (hp p0 (by simp)).1).mpr
                  (by omega)
              exact ih (q1 :: qrest') (M * p0 ^ e p0) (sig * sigma 1 (p0 ^ e p0)) prest
                hnext_ok hprest_len hpw.2 (fun r hr => hp r (by simp [hr])) hcomp.2.2
                (fun x hx => hge2 x (by simp [hx])) hq1_head hc_split hsig_split
                hsigM2.symm hcop_next
            · have hlt_p0 : q0 < p0 := lt_of_le_of_ne hq0p0 (Ne.symm hp0eq)
              have hq1p0 : q1 ≤ p0 := hcomp.2.1 p0 (hp p0 (by simp)).1 hlt_p0
              exact ihq hchk.2 hcomp.2.2 (fun x hx => hge2 x (by simp [hx]))
                (fun a b ha hb => by
                  simp only [List.head?_cons, Option.some.injEq] at ha hb
                  subst ha; subst hb; exact hq1p0)

private lemma pairwise_lt_of_le_nodup {l : List ℕ}
    (hle : l.Pairwise (· ≤ ·)) (hnd : l.Nodup) : l.Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.pairwise_cons, List.nodup_cons] at hle hnd ⊢
    refine ⟨fun b hb => lt_of_le_of_ne (hle.1 b hb) (fun he => hnd.1 (he ▸ hb)), ih hle.2 hnd.2⟩

private lemma numerical_three_step (x c s t u : ℕ)
    (hx : 3 ^ 21 ≤ x)
    (ht : 2 * t + 1 = 3 * x) (hu : 2 * u + 1 = 9 * x)
    (ha : 2 * (3 * (x * c)) < u * s)
    (hd : t * s < 2 * (x * c))
    (h4 : 4 ∣ s) :
    4 * c + 4 ≤ 3 * s ∧ 4 * x < s ∧ 3 * x ≤ c := by
  have htu : (2 * u + 1) * s = (9 * x) * s := congrArg (· * s) hu
  have htt : (2 * t + 1) * s = (3 * x) * s := congrArg (· * s) ht
  have hgt : 4 * c < 3 * s := by
    by_contra! hle
    have hm := Nat.mul_le_mul_left (3 * x) hle
    nlinarith only [ha, htu, hm, Nat.zero_le s]
  have hge4 : 4 * c + 4 ≤ 3 * s := by
    rcases h4 with ⟨m, rfl⟩
    omega
  have hxs : 4 * x < s := by
    have hm := Nat.mul_le_mul_left x hge4
    nlinarith only [hd, htt, hm]
  have hxc : 3 * x ≤ c := by
    by_contra! hclt
    have hc1 : c + 1 ≤ 3 * x := by omega
    have hs1 : 4 * x + 1 ≤ s := by omega
    have h1 : 2 * t * (4 * x + 1) ≤ 2 * t * s := Nat.mul_le_mul_left _ hs1
    have h2 : 2 * t * (4 * x + 1) + (4 * x + 1) = 3 * x * (4 * x + 1) := by
      have := congrArg (· * (4 * x + 1)) ht
      nlinarith only [this]
    nlinarith only [hd, hc1, h1, h2, hx]
  exact ⟨hge4, hxs, hxc⟩

private lemma large_three_impossible (n : ℕ) (hbound : n < 10 ^ 21) (hodd : Odd n)
    (ha : n.Abundant) (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (h3 : 3 ∣ n) (hcard : n.primeFactors.card = 8) (h22 : 22 ≤ n.factorization 3) : False := by
  have hn0 : n ≠ 0 := hodd.pos.ne'
  have p3 : Nat.Prime 3 := by decide
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n.factorization 3 = k + 1 := ⟨n.factorization 3 - 1, by omega⟩
  let c : ℕ := n / 3 ^ n.factorization 3
  have hc_pos : 0 < c := Nat.ordCompl_pos 3 hn0
  have hcop3c : Nat.Coprime 3 c := Nat.coprime_ordCompl p3 hn0
  have hnc : n = 3 ^ (k + 1) * c := by
    have h : 3 ^ n.factorization 3 * c = n := Nat.ordProj_mul_ordCompl_eq_self n 3
    rw [hk] at h
    exact h.symm
  have hnx : n = 3 * (3 ^ k * c) := by
    rw [hnc, pow_succ]
    ring
  have hc_dvd : c ∣ n := ⟨3 ^ (k + 1), by rw [hnc, mul_comm]⟩
  have hc_odd : Odd c := hodd.of_dvd_nat hc_dvd
  have hpow22 : 3 ^ 22 ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hc_hi : c ≤ C_HI := by
    have hle : 3 ^ 22 * c ≤ n := by
      rw [hnc]
      exact Nat.mul_le_mul_right c hpow22
    unfold C_HI
    omega
  have hpf_c : c.primeFactors = n.primeFactors.erase 3 := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨hpp, hpdc, _⟩
      refine ⟨?_, hpp, hpdc.trans hc_dvd, hn0⟩
      rintro rfl
      have h1 : 3 ∣ Nat.gcd 3 c := Nat.dvd_gcd dvd_rfl hpdc
      rw [hcop3c.gcd_eq_one] at h1
      omega
    · rintro ⟨hpne, hpp, hpdn, _⟩
      refine ⟨hpp, ?_, hc_pos.ne'⟩
      rw [hnc] at hpdn
      have hcop_p3 : Nat.Coprime p (3 ^ (k + 1)) :=
        ((Nat.coprime_primes hpp p3).mpr hpne).pow_right (k + 1)
      exact hcop_p3.dvd_of_dvd_mul_left hpdn
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨p3, h3, hn0⟩
  have hcard_c : c.primeFactors.card = 7 := by
    rw [hpf_c, Finset.card_erase_of_mem h3mem, hcard]
  let l : List ℕ := c.primeFactors.sort (· ≤ ·)
  have hl_nd : l.Nodup := Finset.sort_nodup _ _
  have hl_len : l.length = 7 := by
    dsimp [l]
    rw [Finset.length_sort, hcard_c]
  have hl_pw : l.Pairwise (· < ·) := pairwise_lt_of_le_nodup (Finset.pairwise_sort _ _) hl_nd
  have hl_props : ∀ p ∈ l, p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 1 ≤ c.factorization p := by
    intro p hp
    have hpm : p ∈ c.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    have hpf := Nat.mem_primeFactors.mp hpm
    have hodd_p : Odd p := hc_odd.of_dvd_nat hpf.2.1
    have hne3 : p ≠ 3 := by
      rintro rfl
      have h1 : 3 ∣ Nat.gcd 3 c := Nat.dvd_gcd dvd_rfl hpf.2.1
      rw [hcop3c.gcd_eq_one] at h1
      omega
    have hge2 : 2 ≤ p := hpf.1.two_le
    rcases hodd_p with ⟨r, hr⟩
    have hge5 : 5 ≤ p := by omega
    have he1 : 1 ≤ c.factorization p := hpf.1.factorization_pos_of_dvd hc_pos.ne' hpf.2.1
    exact ⟨hpf.1, ⟨r, hr⟩, hge5, he1⟩
  have hpow_c : powProd c.factorization l = c := by
    rw [powProd_eq_finset_prod hl_nd]
    dsimp [l]
    rw [Finset.sort_toFinset]
    exact (Nat.prod_primeFactors_pow_factorization hc_pos.ne').symm
  have hsig_c : sigProd c.factorization l = sigma 1 c := by
    rw [← sigma_powProd hl_nd (fun p hp => (hl_props p hp).1), hpow_c]
  have h4 : 4 ∣ sigma 1 c := four_dvd_sigma_c hc_pos hc_hi hl_len hl_pw hl_props hpow_c hsig_c
  have hx : 3 ^ 21 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  have hdm : 3 ^ k * c ∈ n.properDivisors := by
    apply Nat.mem_properDivisors.mpr
    refine ⟨⟨3, by rw [hnx, mul_comm]⟩, ?_⟩
    have hpos_xc : 0 < 3 ^ k * c := Nat.mul_pos (Nat.pow_pos (by decide)) hc_pos
    omega
  have hdef_xc : sigma 1 (3 ^ k) * sigma 1 c < 2 * (3 ^ k * c) := by
    have h := deficient_sigma (Nat.mul_pos (Nat.pow_pos (by decide)) hc_pos).ne' (hdef _ hdm)
    rwa [isMultiplicative_sigma.map_mul_of_coprime (hcop3c.pow_left k)] at h
  have hAb : 2 * (3 * (3 ^ k * c)) < sigma 1 (3 ^ (k + 1)) * sigma 1 c := by
    have h := Nat.abundant_iff_sum_divisors.mp ha
    rw [← sigma_one_apply, hnc, isMultiplicative_sigma.map_mul_of_coprime (hcop3c.pow_left (k + 1)),
      ← hnc, hnx] at h
    exact h
  have ht : 2 * sigma 1 (3 ^ k) + 1 = 3 * 3 ^ k := by
    calc 2 * sigma 1 (3 ^ k) + 1 = 3 ^ (k + 1) := sigma_three_power k
      _ = 3 * 3 ^ k := by rw [pow_succ]; ring
  have hu : 2 * sigma 1 (3 ^ (k + 1)) + 1 = 9 * 3 ^ k := by
    calc 2 * sigma 1 (3 ^ (k + 1)) + 1 = 3 ^ (k + 1 + 1) := sigma_three_power (k + 1)
      _ = 9 * 3 ^ k := by rw [pow_succ, pow_succ]; ring
  have hstep := numerical_three_step (3 ^ k) c (sigma 1 c) (sigma 1 (3 ^ k))
    (sigma 1 (3 ^ (k + 1))) hx ht hu hAb hdef_xc h4
  have hk21 : k = 21 := by
    by_contra hne
    have hk22 : 22 ≤ k := by omega
    have hx22 : 3 ^ 22 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk22
    have hc22 : 3 * 3 ^ 22 ≤ c := le_trans (Nat.mul_le_mul_left 3 hx22) hstep.2.2
    have hbig : 3 * (3 ^ 22 * (3 * 3 ^ 22)) ≤ n := by
      rw [hnx]
      exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul hx22 hc22)
    omega
  subst hk21
  have hc_lo : C_LO ≤ c := by
    unfold C_LO
    have := hstep.2.2
    omega
  have heq : 3 * sigma 1 c = 4 * c + 4 := by
    by_contra hne
    have hge5 : 4 * c + 5 ≤ 3 * sigma 1 c := by omega
    have htt : (2 * sigma 1 (3 ^ 21) + 1) * sigma 1 c = (3 * 3 ^ 21) * sigma 1 c :=
      congrArg (· * sigma 1 c) ht
    have hs5 : 5 * 3 ^ 21 < sigma 1 c := by
      have hm := Nat.mul_le_mul_left (3 ^ 21) hge5
      nlinarith only [hdef_xc, htt, hm]
    have h1 : 2 * sigma 1 (3 ^ 21) * (5 * 3 ^ 21 + 1) ≤ 2 * sigma 1 (3 ^ 21) * sigma 1 c :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 * sigma 1 (3 ^ 21) * (5 * 3 ^ 21 + 1) + (5 * 3 ^ 21 + 1) =
        3 * 3 ^ 21 * (5 * 3 ^ 21 + 1) := by
      have := congrArg (· * (5 * 3 ^ 21 + 1)) ht
      nlinarith only [this]
    have h3 : 3 * 3 ^ 21 * (5 * 3 ^ 21 + 1) < 4 * 3 ^ 21 * c + (5 * 3 ^ 21 + 1) := by
      nlinarith only [hdef_xc, h1, h2]
    unfold C_HI at hc_hi
    norm_num at h3 hc_hi
    omega
  have hproper : ∀ d : ℕ, d ∣ c → 5 * d ≤ c → 3 * sigma 1 d < 4 * d := by
    intro d hdc h5d
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [zero_dvd_iff] at hdc
      omega
    have hlt_dc : d < c := by omega
    have hdn : d ∈ n.properDivisors := by
      apply Nat.mem_properDivisors.mpr
      refine ⟨hdc.trans hc_dvd, ?_⟩
      calc d < c := hlt_dc
        _ ≤ 3 ^ (21 + 1) * c := Nat.le_mul_of_pos_left c (by positivity)
        _ = n := hnc.symm
    have hsd_lt : sigma 1 d < 2 * d := deficient_sigma hd0 (hdef d hdn)
    have hsd_small : sigma 1 d < 3 ^ 22 := by
      unfold C_HI at hc_hi
      omega
    have h3d_mem : 3 ^ 22 * d ∈ n.properDivisors := by
      apply Nat.mem_properDivisors.mpr
      refine ⟨?_, ?_⟩
      · rcases hdc with ⟨q, hq⟩
        exact ⟨q, by rw [hnc, hq]; ring⟩
      · rw [hnc]
        exact Nat.mul_lt_mul_of_pos_left hlt_dc (by positivity)
    have hcop3d : Nat.Coprime 3 d := hcop3c.coprime_dvd_right hdc
    have h3d_def : sigma 1 (3 ^ 22) * sigma 1 d < 2 * (3 ^ 22 * d) := by
      have h := deficient_sigma (Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero hd0)).ne'
        (hdef _ h3d_mem)
      rwa [isMultiplicative_sigma.map_mul_of_coprime (hcop3d.pow_left 22)] at h
    have h3s_le : 3 * sigma 1 d ≤ 4 * d := by
      have hu22 : (2 * sigma 1 (3 ^ 22) + 1) * sigma 1 d = 3 ^ 23 * sigma 1 d := by
        rw [sigma_three_power 22]
      have hpow : 3 ^ 23 = 3 ^ 22 * 3 := by norm_num
      have hstep1 : 3 ^ 22 * (3 * sigma 1 d) < 3 ^ 22 * (4 * d) + sigma 1 d := by
        nlinarith only [h3d_def, hu22, hpow]
      by_contra! hgt
      have hge1 : 4 * d + 1 ≤ 3 * sigma 1 d := by omega
      have hmul := Nat.mul_le_mul_left (3 ^ 22) hge1
      nlinarith only [hmul, hsd_small, hstep1]
    have hne : 3 * sigma 1 d ≠ 4 * d := by
      intro he
      have hdvd3 : 3 ∣ 4 * d := ⟨sigma 1 d, he.symm⟩
      have hdvd_d : 3 ∣ d := (by decide : Nat.Coprime 3 4).dvd_of_dvd_mul_left hdvd3
      have h1 : 3 ∣ Nat.gcd 3 d := Nat.dvd_gcd dvd_rfl hdvd_d
      rw [hcop3d.gcd_eq_one] at h1
      omega
    omega
  exact checkRem_sound heq hc_lo hc_hi hproper 7 PList 1 1 l checkRem_ok hl_len hl_pw
    (fun p hp => ⟨(hl_props p hp).1, (hl_props p hp).2.2.1, (hl_props p hp).2.2.2⟩)
    PList_complete PList_ge_two
    (fun q0 p0 hq0 hp0 => by
      simp only [PList, List.head?_cons, Option.some.injEq] at hq0
      subst hq0
      have hp0m : p0 ∈ l := List.mem_of_head? hp0
      exact (hl_props p0 hp0m).2.2.1)
    (by simp [hpow_c]) (by simp [hsig_c]) (by simp)
    (fun p _ => Nat.coprime_one_right p)

end OMA.Erdos470R2H1

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2.H1 := by
  intro n hbound hodd ha hdef h3 hcard h22
  exact False.elim (OMA.Erdos470R2H1.large_three_impossible n hbound hodd ha hdef h3 hcard h22)

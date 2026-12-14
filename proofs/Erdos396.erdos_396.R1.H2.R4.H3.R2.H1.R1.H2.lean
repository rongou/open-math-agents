import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H1_R1
/- References:
Ernst Eduard Kummer, Kummer's theorem (1852), https://doi.org/10.1515/crll.1852.44.93
-/
import Mathlib

-- Step H2 of reduction Erdos396.erdos_396.R1.H2.R4.H3.R2.H1.R1 (reductions/Erdos396.erdos_396.R1.H2.R4.H3.R2.H1.R1.lean)
-- Credit: @julianibarz

open Finset

private def highDigits (p r n : ℕ) : ℕ :=
  ∑ i ∈ range r, if p ≤ 2 * (n / p ^ i % p) then 1 else 0

private lemma highDigits_le (p r n : ℕ) : highDigits p r n ≤ r := by
  unfold highDigits
  calc
    _ ≤ ∑ _ ∈ range r, (1 : ℕ) := sum_le_sum fun i _ => by split <;> omega
    _ = r := by simp

private lemma highDigits_carries {p : ℕ} (hp : p.Prime) (r n : ℕ) :
    highDigits p r n ≤ n.centralBinom.factorization p := by
  let B := Nat.log p (n + n) + r + 2
  rw [highDigits, Finset.sum_boole, Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (show Nat.log p (n + n) < B by dsimp [B]; omega)]
  apply card_le_card_of_injOn (fun i => i + 1)
  · intro i hi
    simp only [mem_coe, mem_filter, mem_range] at hi
    simp only [mem_coe, mem_filter, mem_Ico]
    refine ⟨⟨by omega, by dsimp [B]; omega⟩, ?_⟩
    have hmod : p ^ i * (n / p ^ i % p) ≤ n % p ^ (i + 1) := by
      rw [pow_succ, ← Nat.mod_mul_right_div_self]
      exact Nat.mul_div_le _ _
    calc
      p ^ (i + 1) = p ^ i * p := pow_succ _ _
      _ ≤ p ^ i * (2 * (n / p ^ i % p)) := Nat.mul_le_mul_left _ hi.2
      _ = p ^ i * (n / p ^ i % p) + p ^ i * (n / p ^ i % p) := by ring
      _ ≤ _ := Nat.add_le_add hmod hmod
  · intro i _ j _ hij
    exact Nat.add_right_cancel hij

private lemma highDigits_mod (p r n : ℕ) :
    highDigits p r (n % p ^ r) = highDigits p r n := by
  unfold highDigits
  apply sum_congr rfl
  intro i hi
  have hd : p ^ (i + 1) ∣ p ^ r := Nat.pow_dvd_pow _ (mem_range.mp hi)
  have h := congrArg (fun x : ℕ => x / p ^ i) (Nat.mod_mod_of_dvd n hd)
  simp only [pow_succ, Nat.mod_mul_right_div_self] at h
  rw [h]

private def digitWeight (p a : ℕ) : ℕ := if p ≤ 2 * a then 1 else 2

private lemma weight_step (p r n : ℕ) :
    2 ^ (r + 1 - highDigits p (r + 1) n) =
      digitWeight p (n % p) * 2 ^ (r - highDigits p r (n / p)) := by
  have h : highDigits p (r + 1) n =
      highDigits p r (n / p) + (if p ≤ 2 * (n % p) then 1 else 0) := by
    unfold highDigits
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, Nat.div_div_eq_div_mul, pow_succ']
  rw [h]
  unfold digitWeight
  split
  · simp
  · simp only [add_zero]
    have hle := highDigits_le p r (n / p)
    rw [show r + 1 - highDigits p r (n / p) = (r - highDigits p r (n / p)) + 1 by omega,
      pow_succ']

private lemma sum_weights (p r : ℕ) :
    (∑ n ∈ range (p ^ r), 2 ^ (r - highDigits p r n)) =
      (∑ a ∈ range p, digitWeight p a) ^ r := by
  induction r with
  | zero => simp [highDigits]
  | succ r ih =>
    rw [pow_succ p, ← Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ z : Fin (p ^ r) × Fin p, digitWeight p z.2 * 2 ^ (r - highDigits p r z.1) := by
        apply Fintype.sum_equiv finProdFinEquiv.symm
        intro i
        rw [finProdFinEquiv_symm_apply]
        exact weight_step p r i
      _ = _ := by
        rw [Fintype.sum_prod_type, pow_succ, ← ih]
        simp_rw [mul_comm (digitWeight p _), ← Finset.mul_sum]
        rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (digitWeight p) p,
          Fin.sum_univ_eq_sum_range (fun n => 2 ^ (r - highDigits p r n)) (p ^ r)]

private lemma sum_digitWeight (p : ℕ) :
    (∑ a ∈ range p, digitWeight p a) = p + (p + 1) / 2 := by
  unfold digitWeight
  have h : ∀ a : ℕ, (if p ≤ 2 * a then 1 else 2) =
      1 + (if a < (p + 1) / 2 then 1 else 0) := by
    intro a
    split <;> split <;> omega
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_boole]
  have hf : (range p).filter (fun a => a < (p + 1) / 2) = range ((p + 1) / 2) := by
    ext a
    simp only [mem_filter, mem_range]
    omega
  simp [hf]

private lemma card_bad_residues (p s k : ℕ) (hp : 2 ≤ p) (hk : k ≤ s) :
    ((range (p ^ (4 * s))).filter (fun n => highDigits p (4 * s) n < k)).card *
      2 ^ (s - k) ≤ p ^ (4 * s) := by
  let r := 4 * s
  let B := (range (p ^ r)).filter (fun n => highDigits p r n < k)
  let w := p + (p + 1) / 2
  have hmarkov : B.card * 2 ^ (r - k) ≤ w ^ r := by
    calc
      _ = ∑ _ ∈ B, 2 ^ (r - k) := by simp
      _ ≤ ∑ n ∈ B, 2 ^ (r - highDigits p r n) := by
        apply sum_le_sum
        intro n hn
        exact Nat.pow_le_pow_right (by omega) (by have := (mem_filter.mp hn).2; omega)
      _ ≤ ∑ n ∈ range (p ^ r), 2 ^ (r - highDigits p r n) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = _ := by rw [sum_weights, sum_digitWeight]
  have hw : 3 * w ≤ 5 * p := by dsimp [w]; omega
  have hfour : 2 * w ^ 4 ≤ 2 ^ 4 * p ^ 4 := by
    have hpow := Nat.pow_le_pow_left hw 4
    simp only [mul_pow] at hpow
    norm_num at hpow ⊢
    omega
  have hgeom : 2 ^ s * w ^ r ≤ 2 ^ r * p ^ r := by
    have := Nat.pow_le_pow_left hfour s
    simpa only [r, mul_pow, ← pow_mul] using this
  have hrs : s ≤ r := by dsimp [r]; omega
  have hcombined := (Nat.mul_le_mul_left (2 ^ s) hmarkov).trans hgeom
  have hsplit : s + (r - k) = (s - k) + r := by omega
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ r) _ (by positivity)
  calc
    _ = 2 ^ s * (B.card * 2 ^ (r - k)) := by
      change B.card * 2 ^ (s - k) * 2 ^ r = 2 ^ s * (B.card * 2 ^ (r - k))
      rw [mul_left_comm (2 ^ s), mul_assoc B.card, ← pow_add, ← pow_add, hsplit]
    _ ≤ _ := by simpa only [mul_comm (2 ^ r)] using hcombined

private lemma card_bad_prime (p L X s k : ℕ) (hp : p.Prime) (hk : k ≤ s)
    (hL : L ≤ X) (hP : p ^ (4 * s) ≤ X) :
    ((range X).filter (fun m => (m + L).centralBinom.factorization p < k)).card *
      2 ^ (s - k) ≤ 3 * X := by
  let P := p ^ (4 * s)
  let B := (range P).filter (fun n => highDigits p (4 * s) n < k)
  let Q := (X + L) / P + 1
  have hPpos : 0 < P := pow_pos hp.pos _
  have hcard : ((range X).filter
      (fun m => (m + L).centralBinom.factorization p < k)).card ≤ Q * B.card := by
    rw [← card_range Q, ← card_product]
    apply card_le_card_of_injOn (fun m => ((m + L) / P, (m + L) % P))
    · intro m hm
      simp only [mem_coe, mem_filter, mem_range] at hm
      simp only [mem_coe, mem_product, mem_range]
      refine ⟨?_, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hPpos), ?_⟩⟩
      · exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
      · dsimp only [P]
        rw [highDigits_mod]
        exact (highDigits_carries hp _ _).trans_lt hm.2
    · intro a _ b _ hab
      have hq := congrArg Prod.fst hab
      have hr := congrArg Prod.snd hab
      dsimp only at hq hr
      have he : a + L = b + L := by
        rw [← Nat.div_add_mod (a + L) P, ← Nat.div_add_mod (b + L) P, hq, hr]
      omega
  have hblock : Q * P ≤ 3 * X := by
    have hdiv : P * ((X + L) / P) ≤ X + L := Nat.mul_div_le _ _
    change P ≤ X at hP
    rw [Nat.mul_comm Q, show Q = (X + L) / P + 1 from rfl, Nat.mul_add, Nat.mul_one]
    omega
  calc
    _ ≤ (Q * B.card) * 2 ^ (s - k) := Nat.mul_le_mul_right _ hcard
    _ ≤ Q * P := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (card_bad_residues p s k hp.two_le hk)
    _ ≤ _ := hblock

private lemma le_dyadic (a : ℕ) : a ≤ 2 ^ a := by
  induction a with
  | zero => simp
  | succ a ha =>
    rw [pow_succ]
    have : 0 < (2 : ℕ) ^ a := by positivity
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R2_H1_R1.H2 := by
  classical
  intro L hL
  let d := (2 * L) * (4 * (4 * L + 2))
  have hd : 2 ≤ d := by
    dsimp [d]
    nlinarith
  refine ⟨d, hd, 6 * L + 1, ?_⟩
  intro t ht
  let X := 2 ^ (d * t)
  let s := (4 * L + 2) * t
  let k := 4 * L * t
  let primes := (range (2 * L + 1)).filter Nat.Prime
  let bad (p : ℕ) := (range X).filter (fun m => (m + L).centralBinom.factorization p < k)
  have hsk : s - k = 2 * t := by
    simp only [s, k, Nat.add_mul, Nat.add_sub_cancel_left]
  have hks : k ≤ s := by
    simp [s, k, Nat.add_mul]
  have hdpos : 1 ≤ d := by omega
  have htpos : 1 ≤ t := by omega
  have hdt : t ≤ d * t := by
    simpa using Nat.mul_le_mul_right t hdpos
  have hLX : L ≤ X := by
    refine (le_dyadic L).trans (Nat.pow_le_pow_right (by omega) ?_)
    omega
  have hprime : ∀ p ∈ primes, (bad p).card * 2 ^ (2 * t) ≤ 3 * X := by
    intro p hp
    obtain ⟨hpL, hp⟩ := mem_filter.mp hp
    have hpL' : p ≤ 2 * L := by
      have := mem_range.mp hpL
      omega
    have hpow : p ^ (4 * s) ≤ X := by
      calc
        _ ≤ (2 ^ (2 * L)) ^ (4 * s) :=
          Nat.pow_le_pow_left (hpL'.trans (le_dyadic _)) _
        _ = X := by
          rw [← pow_mul]
          congr 1
          dsimp [X, s, d]
          ring
    simpa only [bad, hsk] using card_bad_prime p L X s k hp hks hLX hpow
  have hc : ((range X).filter (fun m => ∃ p, p.Prime ∧ p ≤ 2 * L ∧
      (m + L).centralBinom.factorization p < k)).card ≤ ∑ p ∈ primes, (bad p).card := by
    refine (card_le_card (t := primes.biUnion bad) ?_).trans card_biUnion_le
    intro m hm
    obtain ⟨hm, p, hp, hpL, hv⟩ := mem_filter.mp hm
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩,
      mem_filter.mpr ⟨hm, hv⟩⟩
  have hcount : primes.card ≤ 2 * L := by
    have hsub : primes ⊆ (range (2 * L + 1)).erase 0 := by
      intro p hp
      obtain ⟨hr, hp⟩ := mem_filter.mp hp
      exact mem_erase.mpr ⟨hp.ne_zero, hr⟩
    have := card_le_card hsub
    simpa [card_erase_of_mem (mem_range.mpr (by omega : 0 < 2 * L + 1))] using this
  have hsum : (∑ p ∈ primes, (bad p).card) * 2 ^ (2 * t) ≤ 6 * L * X := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ _ ∈ primes, 3 * X := sum_le_sum hprime
      _ = primes.card * (3 * X) := by simp
      _ ≤ (2 * L) * (3 * X) := Nat.mul_le_mul_right _ hcount
      _ = _ := by ring
  have hscalar : 6 * L ≤ 2 ^ (t - 1) :=
    (le_dyadic _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hexp : d * t + (t - 1) = ((d - 1) * t - 1) + 2 * t := by
    have he : d * t = (d - 1) * t + t := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    have ht' : t ≤ (d - 1) * t := by
      simpa using Nat.mul_le_mul_right t (show 1 ≤ d - 1 by omega)
    omega
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ (2 * t)) _ (by positivity)
  calc
    _ ≤ (∑ p ∈ primes, (bad p).card) * 2 ^ (2 * t) := Nat.mul_le_mul_right _ hc
    _ ≤ 6 * L * X := hsum
    _ ≤ 2 ^ (t - 1) * X := Nat.mul_le_mul_right _ hscalar
    _ = _ := by rw [mul_comm (2 ^ (t - 1)), show X = 2 ^ (d * t) from rfl,
      ← pow_add, ← pow_add, hexp]

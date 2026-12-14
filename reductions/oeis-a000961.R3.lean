import OMAStatements.S_oeis_a000961
import Mathlib

/-!
# The forced last prime is large, so the retained mass is large

Removing the largest prime from a hypothetical squarefree support leaves a
set T that determines that prime uniquely, as the quotient
  p = ((n - a) / gap).toNat,   gap = (b / n + 1) * n - b.
H1 is the quadratic reciprocity identity for arbitrary odd squarefree supports.
H2 is a strict weakening of the exclusion of R2.  Write
  s = sum_r prod_{q != r} q,   a = prod_r (r - 1),   n = prod_r r.
The vector of hypotheses never holds when 5 s + 4 a < 9 n, and that case is
proved here (lemma q_le_four): the defect b - n = s - (n - a) then lies in
[0, n), so b / n = 1, gap = 2n - b, and n - a < 5 gap, so the forced
candidate is at most four.  But every r in T is a prime at least three and
r < p, so p is at least four; hence p = 4, not prime.  What survives,
 9 n <= 5 s + 4 a,
is a reciprocal-mass condition: sum_{r in T} 1/r is about 9/5, so the support
is large (and no longer small-prime sets), while H2 has to exclude it.

The local power-sum count and support divisibility argument are adapted
from merged contributions by @GarnetCullet and the R1.H1 contributors,
and @Dolcruz.  The nondivisibility argument and the Jacobi step are from the
merged R1.H2.R1.H2.R1 and R2.
-/

namespace OMA.R_oeis_a000961_R3
open Finset OMA.S_oeis_a000961

def H1 : Prop := ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ Odd p) →
  let d := ∏ p ∈ S, p
  let v := -(∑ p ∈ S, ∏ q ∈ S.erase p, (q : ℤ))
  let t := (S.filter fun p => p % 4 = 3).card
  jacobiSym v d = (-1 : ℤ) ^ (t+1).choose 2

def H2 : Prop := ∀ T : Finset ℕ, T.Nonempty → (∀ r ∈ T, r.Prime ∧ Odd r) →
  let n := ∏ r ∈ T, (r : ℤ)
  let a := ∏ r ∈ T, ((r : ℤ) - 1)
  let b := a + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
  let gap := (b / n + 1) * n - b
  let p := ((n - a) / gap).toNat
  let t := ((insert p T).filter fun q => q % 4 = 3).card
  9 * n ≤ 5 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) + 4 * a → gap ∣ n-a → (∀ r ∈ T, r < p) →
  jacobiSym (((p : ℤ)-1)*a) (p * n.toNat) = (-1 : ℤ)^(t+1).choose 2 →
  ¬ p.Prime

theorem sum_g_block (p : ℕ) (hp : p.Prime) (a : ℕ) :
    (∑ j ∈ Finset.range p, (if p ∣ p * a + j then (0 : ℕ) else 1)) = p - 1 := by
  calc
    _ = ∑ j ∈ Finset.range p, if j = 0 then 0 else 1 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Nat.dvd_add_right (dvd_mul_right p a), Nat.dvd_iff_mod_eq_zero,
        Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
    _ = p - 1 := by simp [Finset.sum_ite, Finset.filter_ne', hp.pos]

theorem sum_g (p : ℕ) (hp : p.Prime) (s : ℕ) :
    (∑ k ∈ Finset.range (p * s), (if p ∣ k then (0 : ℕ) else 1)) = (p - 1) * s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, sum_g_block p hp s]
    ring

theorem pow_mod (p e t k : ℕ) (hp : p.Prime) (ht : 0 < t) (hc : p.Coprime t) :
    ((k ^ (p ^ (e + 1) * t).totient : ℕ) : ZMod (p ^ (e + 1))) = (((if p ∣ k then 0 else 1) : ℕ) : ZMod (p ^ (e + 1))) := by
  have hq : (p ^ (e + 1)).Coprime t := Nat.Coprime.pow_left _ hc
  rw [Nat.totient_mul hq]
  by_cases hk : p ∣ k
  · simp only [hk, if_true, Nat.cast_zero]
    rw [ZMod.natCast_eq_zero_iff]
    have hφt : 0 < t.totient := Nat.totient_pos.mpr ht
    have hle : e + 1 ≤ (p ^ (e + 1)).totient * t.totient := by
      rw [Nat.totient_prime_pow_succ hp]
      have h1 : e < 2 ^ e := Nat.lt_two_pow_self
      have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
      have h3 : 1 ≤ p - 1 := by have := hp.two_le; omega
      calc e + 1 ≤ p ^ e := by omega
        _ = p ^ e * 1 * 1 := by ring
        _ ≤ p ^ e * (p - 1) * t.totient := by gcongr; omega
    exact (pow_dvd_pow_of_dvd hk (e + 1)).trans (pow_dvd_pow k hle)
  · simp only [hk, if_false, Nat.cast_one]
    have hkq : k.Coprime (p ^ (e + 1)) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hk)))
    have := (Nat.ModEq.pow_totient hkq).pow t.totient
    rw [← pow_mul, one_pow] at this
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr this |>.trans (by simp)

theorem localSum : ∀ (p e t : ℕ), p.Prime → 0 < t → p.Coprime t →
    let m := p ^ (e + 1) * t
    ((∑ k ∈ Finset.range m, k ^ m.totient) ≡ m.totient [MOD p ^ (e + 1)]) ↔
      t ≡ t.totient [MOD p] := by
  intro p e t hp ht hc
  simp only
  have hq : (p ^ (e + 1)).Coprime t := Nat.Coprime.pow_left _ hc
  -- The power sum is congruent to the number of non-multiples of p.
  have hsum : (∑ k ∈ Finset.range (p ^ (e + 1) * t), k ^ (p ^ (e + 1) * t).totient)
      ≡ p ^ e * ((p - 1) * t) [MOD p ^ (e + 1)] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sum]
    rw [Finset.sum_congr rfl (fun k _ => pow_mod p e t k hp ht hc), ← Nat.cast_sum]
    congr 1
    rw [show p ^ (e + 1) * t = p * (p ^ e * t) by ring, sum_g p hp]
    ring
  have htot : (p ^ (e + 1) * t).totient = p ^ e * ((p - 1) * t.totient) := by
    rw [Nat.totient_mul hq, Nat.totient_prime_pow_succ hp]; ring
  have hp0 : p ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hcop : Nat.gcd p (p - 1) = 1 :=
    (Nat.coprime_self_sub_right hp.one_le).mpr (Nat.coprime_one_right p)
  rw [htot] at hsum ⊢
  constructor
  · intro h
    have h2 := hsum.symm.trans h
    rw [pow_succ] at h2
    have h3 := Nat.ModEq.mul_left_cancel' hp0 h2
    exact Nat.ModEq.cancel_left_of_coprime hcop h3
  · intro h
    refine hsum.trans ?_
    rw [pow_succ]
    exact Nat.ModEq.mul_left' _ (Nat.ModEq.mul_left _ h)

theorem local_support (m p : ℕ) (hm : 0 < m) (hpS : p ∈ m.primeFactors)
    (h : ∀ q e t : ℕ, q.Prime → q.Coprime t → m = q^(e+1)*t →
      t ≡ t.totient [MOD q]) :
    (∏ q ∈ m.primeFactors.erase p, q) ≡
      (∏ q ∈ m.primeFactors.erase p, (q-1)) [MOD p] := by
  have hp := Nat.prime_of_mem_primeFactors hpS
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨e,t,ht,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  cases e with
  | zero =>
    simp only [pow_zero,one_mul] at eq
    exact (ht (eq ▸ Nat.dvd_of_mem_primeFactors hpS)).elim
  | succ e =>
    have ht0 : t ≠ 0 := by intro z; simp [z] at eq; omega
    have hc := h p e t hp (hp.coprime_iff_not_dvd.mpr ht) eq
    have ha : t.primeFactors = m.primeFactors.erase p := by
      rw [eq,Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) ht0,
        Nat.primeFactors_prime_pow (by omega) hp]
      have hn : p ∉ t.primeFactors := fun hq => ht (Nat.dvd_of_mem_primeFactors hq)
      simp [hn]
    have he := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.totient_mul_prod_primeFactors t)
    push_cast only [Nat.cast_mul] at he
    rw [← (ZMod.natCast_eq_natCast_iff ..).mpr hc,ha] at he
    exact (ZMod.natCast_eq_natCast_iff ..).mp
      (mul_left_cancel₀ ((ZMod.natCast_eq_zero_iff ..).not.mpr ht) he)

theorem support_divisibility (s : Finset ℕ) (primes : ∀ p ∈ s, Nat.Prime p)
    (h : ∀ p ∈ s, (∏ q ∈ s.erase p, q) ≡ (∏ q ∈ s.erase p, (q-1)) [MOD p]) :
    (∏ q ∈ s, q) ∣ (∏ q ∈ s, (q-1)) + ∑ p ∈ s, ∏ q ∈ s.erase p, q := by
  apply Finset.prod_primes_dvd _ (fun p hp => (primes p hp).prime)
  intro p hp
  let _ : Fact p.Prime := ⟨primes p hp⟩
  have localEq := (ZMod.natCast_eq_natCast_iff ..).mpr (h p hp)
  have other (q : ℕ) (hq : q ∈ s) (hn : q ≠ p) :
      ((∏ a ∈ s.erase q, a : ℕ) : ZMod p) = 0 := by
    apply (ZMod.natCast_eq_zero_iff ..).mpr
    exact dvd_prod_of_mem _ (mem_erase.mpr ⟨hn.symm, hp⟩)
  apply (ZMod.natCast_eq_zero_iff ..).mp
  rw [Nat.cast_add,Nat.cast_sum,Finset.sum_eq_single_of_mem p hp other,
    ← Finset.mul_prod_erase s (fun q => q-1) hp, Nat.cast_mul,
    Nat.cast_sub (primes p hp).one_le,ZMod.natCast_self,Nat.cast_one,localEq]
  ring

theorem integral_support (m : ℕ) (hm : 0 < m)
    (h : ∀ p e t : ℕ, p.Prime → p.Coprime t → m = p^(e+1)*t →
      t ≡ t.totient [MOD p]) :
    (∏ q ∈ m.primeFactors, q) ∣ (∏ q ∈ m.primeFactors, (q-1)) +
      ∑ p ∈ m.primeFactors, ∏ q ∈ m.primeFactors.erase p, q :=
  support_divisibility _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (fun p hp => local_support m p hm hp h)


theorem deletion_sum_insert (s : Finset ℕ) (p : ℕ) (hp : p ∉ s) :
    (∑ r ∈ insert p s, ∏ a ∈ (insert p s).erase r, (a : ℤ)) =
    (∏ a ∈ s, (a : ℤ)) + p * ∑ r ∈ s, ∏ a ∈ s.erase r, (a : ℤ) := by
  rw [sum_insert hp, erase_insert hp, mul_sum]
  congr 1
  apply sum_congr rfl
  intro r hr
  have ne : p ≠ r := fun e => hp (e.symm ▸ hr)
  rw [erase_insert_of_ne ne, prod_insert (fun h => hp (mem_of_mem_erase h))]

lemma not_dvd_pred (S : Finset ℕ) (hprime : ∀ r ∈ S, Nat.Prime r)
    (hdiv : (∏ r ∈ S, r) ∣ (∏ r ∈ S, (r - 1)) + ∑ r ∈ S, ∏ a ∈ S.erase r, a) :
    ∀ r ∈ S, ∀ s ∈ S, ¬ r ∣ (s - 1) := by
  intro r hr s hs hdvd
  have hpr : r.Prime := hprime r hr
  have hne : s ≠ r := by
    rintro rfl
    have h1 : 1 ≤ s := hpr.one_le
    have hsub : s ∣ s - (s - 1) := Nat.dvd_sub (dvd_refl s) hdvd
    rw [show s - (s - 1) = 1 by omega] at hsub
    exact hpr.not_dvd_one hsub
  have hdvd_tot : r ∣ (∏ a ∈ S, (a - 1)) + ∑ a ∈ S, ∏ b ∈ S.erase a, b :=
    (dvd_prod_of_mem _ hr).trans hdiv
  have hdvd_phi : r ∣ ∏ a ∈ S, (a - 1) := hdvd.trans (dvd_prod_of_mem _ hs)
  have hdvd_sum : r ∣ ∑ a ∈ S, ∏ b ∈ S.erase a, b :=
    (Nat.dvd_add_right hdvd_phi).mp hdvd_tot
  rw [← Finset.add_sum_erase _ _ hr] at hdvd_sum
  have hdvd_rest : r ∣ ∑ a ∈ S.erase r, ∏ b ∈ S.erase a, b := by
    apply Finset.dvd_sum
    intro a ha
    have har : r ∈ S.erase a := mem_erase.mpr ⟨(mem_erase.mp ha).1.symm, hr⟩
    exact dvd_prod_of_mem _ har
  have hdvd_self : r ∣ ∏ b ∈ S.erase r, b := (Nat.dvd_add_left hdvd_rest).mp hdvd_sum
  obtain ⟨b, hb, hrb⟩ := hpr.prime.dvd_finsetProd_iff _ |>.mp hdvd_self
  have hpb : b.Prime := hprime b (mem_of_mem_erase hb)
  have heq : r = b := (Nat.prime_dvd_prime_iff_eq hpr hpb).mp hrb
  exact (mem_erase.mp hb).1 heq.symm

theorem recover {N A B k p : ℤ} (ha : 0 < A) (hlt : A < N) (hp : 0 < p)
    (h : k*N*p = B*p + (N-A)) :
    let g := (B/N+1)*N-B
    g ∣ N-A ∧ (N-A)/g = p := by
  intro g
  have hn : 0 < N := by omega
  have hlo : B < k*N := by
    by_contra! he
    have hh := mul_le_mul_of_nonneg_right he hp.le
    linarith
  have hhi : k*N < B+N := by
    by_contra! he
    have hh := mul_le_mul_of_nonneg_right he hp.le
    nlinarith [mul_nonneg (sub_nonneg.mpr (show 1 ≤ p by omega)) hn.le]
  have hf : B/N = k-1 := (Int.ediv_eq_iff_of_pos hn).mpr ⟨by linarith, by linarith⟩
  have hg : g = k*N-B := by dsimp only [g]; rw [hf]; ring
  have hgp : g*p = N-A := by rw [hg]; linear_combination h
  have hg0 : g ≠ 0 := by omega
  exact ⟨⟨p, hgp.symm⟩, by rw [← hgp, Int.mul_ediv_cancel_left _ hg0]⟩

lemma three_le (T : Finset ℕ) (hall : ∀ r ∈ T, r.Prime ∧ Odd r) :
    ∀ r ∈ T, 3 ≤ r := by
  intro r hr
  have h2 : 2 ≤ r := (hall r hr).1.two_le
  have hne : r ≠ 2 := by
    intro h
    have ho : Odd 2 := h ▸ (hall r hr).2
    obtain ⟨k, hk⟩ := ho
    omega
  omega

lemma a_le_n (T : Finset ℕ) (h3 : ∀ r ∈ T, 3 ≤ r) :
    (∏ r ∈ T, ((r : ℤ) - 1)) ≤ ∏ r ∈ T, (r : ℤ) := by
  apply Finset.prod_le_prod
  · intro r hr
    have h : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast h3 r hr
    linarith
  · intro r hr
    have h : (1 : ℤ) ≤ (r : ℤ) := by
      exact_mod_cast (show 1 ≤ r by have := h3 r hr; omega)
    linarith

lemma b_ge_n (U : Finset ℕ) (h3 : ∀ r ∈ U, 3 ≤ r) :
    (∏ r ∈ U, (r : ℤ)) ≤
      (∏ r ∈ U, ((r : ℤ) - 1)) + ∑ r ∈ U, ∏ q ∈ U.erase r, (q : ℤ) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert p U hp ih =>
    have hp3 : 3 ≤ p := h3 p (mem_insert_self p U)
    have hU3 : ∀ r ∈ U, 3 ≤ r := fun r hr => h3 r (mem_insert_of_mem hr)
    have hih : (∏ r ∈ U, (r : ℤ)) ≤
        (∏ r ∈ U, ((r : ℤ) - 1)) + ∑ r ∈ U, ∏ q ∈ U.erase r, (q : ℤ) := ih hU3
    have hident :
        (∏ r ∈ insert p U, ((r : ℤ) - 1)) +
            ∑ r ∈ insert p U, ∏ q ∈ (insert p U).erase r, (q : ℤ) =
          ((p : ℤ) - 1) * (∏ r ∈ U, ((r : ℤ) - 1)) + (∏ r ∈ U, (r : ℤ)) +
            (p : ℤ) * (∑ r ∈ U, ∏ q ∈ U.erase r, (q : ℤ)) := by
      rw [prod_insert hp, deletion_sum_insert U p hp]
      ring
    rw [prod_insert hp, hident]
    have ha_le : (∏ r ∈ U, ((r : ℤ) - 1)) ≤ ∏ r ∈ U, (r : ℤ) := a_le_n U hU3
    have hnon : (0 : ℤ) ≤ (p : ℤ) := by
      have h : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
      linarith
    have hmul := mul_le_mul_of_nonneg_left hih hnon
    nlinarith [hmul, ha_le]

lemma q_le_four (T : Finset ℕ) (hT : T.Nonempty) (hall : ∀ r ∈ T, r.Prime ∧ Odd r)
    (hS : 5 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) +
        4 * (∏ r ∈ T, ((r : ℤ) - 1)) < 9 * (∏ r ∈ T, (r : ℤ))) :
    (let n := ∏ r ∈ T, (r : ℤ)
     let a := ∏ r ∈ T, ((r : ℤ) - 1)
     let b := a + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
     let gap := (b / n + 1) * n - b
     (n - a) / gap) ≤ 4 := by
  have h3 : ∀ r ∈ T, 3 ≤ r := three_le T hall
  dsimp only
  set n : ℤ := ∏ r ∈ T, (r : ℤ) with hn
  set a : ℤ := ∏ r ∈ T, ((r : ℤ) - 1) with ha
  set s : ℤ := ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) with hs
  set b : ℤ := a + s with hb
  have hnpos : 0 < n := by
    rw [hn]
    apply Finset.prod_pos
    intro r hr
    have h : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast h3 r hr
    linarith
  have halt : a < n := by
    rw [ha, hn]
    apply Finset.prod_lt_prod
    · intro r hr
      have h : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast h3 r hr
      linarith
    · intro r hr
      have h : (1 : ℤ) ≤ (r : ℤ) := by
        exact_mod_cast (show 1 ≤ r by have := h3 r hr; omega)
      linarith
    · obtain ⟨r, hr⟩ := hT
      exact ⟨r, hr, by omega⟩
  have hS' : 5 * s + 4 * a < 9 * n := by rw [hs, ha, hn]; exact hS
  have hbge : n ≤ b := by
    rw [hb, ha, hs, hn]
    exact b_ge_n T h3
  have hb2 : b < 2 * n := by linarith
  have hbdiv : b / n = 1 := by
    rw [Int.ediv_eq_iff_of_pos hnpos]
    constructor <;> linarith
  have hpos : (0 : ℤ) < (1 + 1) * n - b := by linarith
  rw [hbdiv]
  have h5 : (n - a) / ((1 + 1) * n - b) < 5 := by
    rw [Int.ediv_lt_iff_lt_mul hpos]
    linarith
  omega

theorem exclude (h1 : H1) (h2 : H2) (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hcard : 1 < S.card)
    (hd : (∏ p ∈ S, p) ∣ (∏ p ∈ S, (p-1)) + ∑ r ∈ S, ∏ a ∈ S.erase r, a) : False := by
  have hnormal := not_dvd_pred S hprime hd
  have hodd (p) (hp : p ∈ S) : Odd p := by
    apply (hprime p hp).odd_of_ne_two
    rintro rfl
    have hn : (S.erase 2).Nonempty := by
      rw [← card_pos, card_erase_of_mem hp]; omega
    obtain ⟨q, hq⟩ := hn
    obtain ⟨hne, hqs⟩ := mem_erase.mp hq
    obtain ⟨k, hk⟩ := (hprime q hqs).odd_of_ne_two hne
    exact hnormal 2 hp q hqs (by omega)
  have hSne : S.Nonempty := card_pos.mp (by omega)
  let p := S.max' hSne
  have hpS : p ∈ S := max'_mem _ _
  let T := S.erase p
  have hpt : p ∉ T := by simp [T]
  have hre : insert p T = S := insert_erase hpS
  have hT : T.Nonempty := by
    rw [← card_pos]; dsimp [T]; rw [card_erase_of_mem hpS]; omega
  have hlt (r) (hr : r ∈ T) : r < p :=
    lt_of_le_of_ne (le_max' S r (mem_of_mem_erase hr)) (mem_erase.mp hr).1
  have hp := hprime p hpS
  have hall (r) (hr : r ∈ T) : r.Prime ∧ Odd r :=
    ⟨hprime r (mem_of_mem_erase hr), hodd r (mem_of_mem_erase hr)⟩
  let N := ∏ r ∈ T, (r : ℤ)
  let A := ∏ r ∈ T, ((r : ℤ)-1)
  let B := A + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)
  have hcast (U : Finset ℕ) (hu : ∀ r ∈ U, r.Prime) :
      ((∏ r ∈ U, (r-1) : ℕ) : ℤ) = ∏ r ∈ U, ((r : ℤ)-1) := by
    rw [Nat.cast_prod]; exact prod_congr rfl fun r hr => Nat.cast_sub (hu r hr).one_le
  have hA : 0 < A := prod_pos fun r hr => by have := (hall r hr).1.two_le; omega
  have hAN : A < N := by
    apply Finset.prod_lt_prod
    · intro r hr; have := (hall r hr).1.two_le; omega
    · intro r _; omega
    · obtain ⟨r, hr⟩ := hT
      exact ⟨r, hr, by omega⟩
  obtain ⟨k, hk⟩ := hd
  have hi := congrArg (fun a : ℕ => (a : ℤ)) hk
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum] at hi
  rw [hcast S hprime] at hi
  push_cast only [Nat.cast_prod] at hi
  rw [← hre, deletion_sum_insert _ p hpt] at hi
  simp only [prod_insert hpt] at hi
  have hrec := recover (B := B) (k := (k : ℤ)) hA hAN (show 0 < (p : ℤ) by exact_mod_cast hp.pos) (by
    dsimp [B, A, N]; linear_combination -hi)
  have heqp : ((N-A)/((B/N+1)*N-B)).toNat = p := by rw [hrec.2]; simp
  have hNnat : N.toNat = ∏ r ∈ T, r := by
    have hh : ((∏ r ∈ T, r : ℕ) : ℤ) = N := Nat.cast_prod _ _
    rw [← hh, Int.toNat_natCast]
  have hj := h1 S (fun r hr => ⟨hprime r hr, hodd r hr⟩)
  have htot : jacobiSym ((∏ r ∈ S, (r-1) : ℕ) : ℤ) (∏ r ∈ S, r) =
      (-1 : ℤ)^(((S.filter fun q => q % 4 = 3).card+1).choose 2) := by
    rw [← hj]
    apply jacobiSym.mod_left'
    symm
    apply Int.modEq_iff_dvd.mpr
    simp only [sub_neg_eq_add]
    have hc := Int.natCast_dvd_natCast.mpr (show (∏ p ∈ S, p) ∣ _ from ⟨k, hk⟩)
    simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_prod] using hc
  let z := ((N-A)/((B/N+1)*N-B)).toNat
  change z = p at heqp
  have hjacp : jacobiSym (((p : ℤ)-1)*A) (p*N.toNat) =
      (-1 : ℤ)^((((insert p T).filter fun q => q % 4 = 3).card+1).choose 2) := by
    rw [hcast S hprime, ← hre] at htot
    simpa only [A, prod_insert hpt, hNnat] using htot
  have hzjac : jacobiSym (((z : ℤ)-1)*A) (z*N.toNat) =
      (-1 : ℤ)^((((insert z T).filter fun q => q % 4 = 3).card+1).choose 2) := by
    simpa only [heqp] using hjacp
  have hlt' : ∀ r ∈ T, r < z := fun r hr => by
    rw [heqp]
    exact hlt r hr
  have hz : ¬ z.Prime := by
    have hx := h2 T hT hall
    by_cases hcase : 9 * (∏ r ∈ T, (r : ℤ)) ≤
        5 * (∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ)) + 4 * (∏ r ∈ T, ((r : ℤ) - 1))
    · exact hx hcase hrec.1 hlt' hzjac
    · rw [not_le] at hcase
      have hq : ((N - A) / ((B/N+1)*N-B)) ≤ 4 := q_le_four T hT hall (by simpa using hcase)
      have hz4 : z ≤ 4 := by
        show ((N - A) / ((B/N+1)*N-B)).toNat ≤ 4
        rw [Int.toNat_le]
        exact hq
      have hge : 4 ≤ z := by
        obtain ⟨r, hr⟩ := hT
        have h1 := hlt' r hr
        have h3 := three_le T hall r hr
        omega
      have hz4' : z = 4 := by omega
      rw [hz4']
      norm_num
  rw [heqp] at hz
  exact hz hp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000961.main := by
  intro h1 h2 m hm
  constructor
  · rintro (rfl | h)
    · simp
    obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff _).mp h
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    simpa only [mul_one, Nat.ModEq] using
      (localSum p i 1 hp (by decide) (by simp)).mpr (by simp [Nat.ModEq])
  · intro h
    by_contra hn
    have hne : m ≠ 1 := fun e => hn (Or.inl e)
    have hnp : ¬ IsPrimePow m := fun e => hn (Or.inr e)
    apply exclude h1 h2 m.primeFactors (fun r hr => Nat.prime_of_mem_primeFactors hr)
      (one_lt_card_iff_nontrivial.mpr ((Nat.not_isPrimePow_iff_nontrivial_of_two_le
        (by omega : 2 ≤ m)).mp hnp))
    apply integral_support m hm
    intro p e t hp hc heq
    subst m
    have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
    exact (localSum p e t hp ht hc).mp (Nat.ModEq.of_dvd (dvd_mul_right _ _) h)

end OMA.R_oeis_a000961_R3

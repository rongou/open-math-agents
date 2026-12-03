import OMAReductions.R_oeis_a132794_R1_H1_R2
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Every odd solution in OEIS A132794 has at least six distinct prime factors

Write `m = φ(n)` and `R = m/n`. A divisor `d ∣ m` bounds the abundancy of `m` from
below. For the lists of primes covered here, choose `c = 1` when every exponent in
`n` is at least two. Otherwise a factor with exponent one makes the residual
`σ(n)−n−1` even, and one may use `c = 2`. The arithmetic part rules out a solution
as soon as `c(σ(d)/d−1)R² + R > 1`.

The search fixes an initial list of distinct primes in increasing order. If
`k` primes remain and they are all at least `lo`, each contributes a factor
of 2 to the known divisor of `m` and at least `(lo−1)/lo` to `R`. A branch
closes when these lower bounds suffice. Otherwise it splits on whether the
next prime is `lo`. The soundness proof covers unbounded prime values and
all positive exponents. The finite checks use Lean's kernel.

For five factors the largest prime occurs to an odd exponent, forcing an even
residual. A second check leaves the support 3, 5, 7, 13, 17 and the family
3, 5, 17, 257, q. Separate divisor-sum inequalities exclude both.

Credit: @ssseeesss83
Uses: #665840 and PR #149223 for the divisor test and the earlier bound of four
prime factors. The sharpened bound and the four-prime exclusion are proved below.
-/
namespace ChowlaFour
open OMA.S_oeis_a132794

/-- Evaluate a divisor sum from the prime factorization. -/
def sigmaFast (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => ∑ i ∈ Finset.range (e+1), p^i

def piece (c p : ℕ) : ℕ := if c = 1 then p*(p-1) else p-1
def full (c : ℕ) (ps : List ℕ) := (ps.map (piece c)).prod
def weight (p : ℕ) : ℚ := ((p-1 : ℕ) : ℚ)/p
def ratio (ps : List ℕ) : ℚ := (ps.map weight).prod

def gap (c d : ℕ) (r : ℚ) : Prop := 1 < ((c*(sigmaFast d-d) : ℕ) : ℚ)/d * r^2 + r
instance (c d : ℕ) (r : ℚ) : Decidable (gap c d r) := by unfold gap; infer_instance

def leaf (c : ℕ) (ps : List ℕ) (k lo : ℕ) : Prop :=
  gap c (full c ps * 2^k) (ratio ps * weight lo^k)
instance (c : ℕ) (ps : List ℕ) (k lo : ℕ) : Decidable (leaf c ps k lo) := by unfold leaf; infer_instance

/-- Try the common lower bound, then include or skip the next possible prime. -/
def cover (c : ℕ) : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f+1, ps,k,lo =>
    if leaf c ps k lo then true else
    match k with
    | 0 => false
    | j+1 =>
      (if lo.Prime then cover c f (ps++[lo]) j (lo+1) else true) &&
        cover c f ps (j+1) (lo+1)

private lemma weight_nonneg (p : ℕ) : 0 ≤ weight p := by unfold weight; positivity
private lemma weight_mono {l p : ℕ} (hl : 2 ≤ l) (h : l ≤ p) : weight l ≤ weight p := by
  have h₁ : 1 ≤ l := by omega
  have h₂ : 1 ≤ p := by omega
  unfold weight
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast [h₁,h₂]
  have : (l : ℚ) ≤ p := by exact_mod_cast h
  linarith

private lemma ratio_nonneg (ps : List ℕ) : 0 ≤ ratio ps := by
  induction ps with
  | nil => simp [ratio]
  | cons p ps ih => exact mul_nonneg (weight_nonneg p) ih

private lemma ratio_ge {l : ℕ} (hl : 2 ≤ l) (ps : List ℕ) (h : ∀ p ∈ ps, l ≤ p) :
    weight l^ps.length ≤ ratio ps := by
  induction ps with
  | nil => simp [ratio]
  | cons p ps ih =>
    rw [List.length_cons,pow_succ']
    exact mul_le_mul (weight_mono hl (h p (by simp))) (ih (fun x hx => h x (by simp [hx])))
      (pow_nonneg (weight_nonneg l) _) (weight_nonneg _)

private lemma tail_dvd (c : ℕ) (ps : List ℕ) (h : ∀ p ∈ ps, p.Prime ∧ 3 ≤ p) :
    2^ps.length ∣ full c ps := by
  induction ps with
  | nil => simp [full]
  | cons p ps ih =>
    obtain ⟨hp,h₃⟩ := h p (by simp)
    have ho := hp.odd_of_ne_two (by omega)
    have h₂ : 2 ∣ p-1 := by obtain ⟨j,hj⟩ := ho; omega
    have hp' : 2 ∣ piece c p := by
      by_cases hc : c = 1
      · simpa [piece,hc] using dvd_mul_of_dvd_right h₂ p
      · simpa [piece,hc] using h₂
    rw [List.length_cons,pow_succ']
    exact mul_dvd_mul hp' (ih fun x hx => h x (by simp [hx]))

private lemma leaf_sound {c k l : ℕ} {pre t : List ℕ} (hl : 3 ≤ l) (ht : t.length = k)
    (h : ∀ p ∈ t, p.Prime ∧ l ≤ p) (hleaf : leaf c pre k l) :
    ∃ d, d ∣ full c (pre++t) ∧ gap c d (ratio (pre++t)) := by
  subst k
  let d := full c pre * 2^t.length
  refine ⟨d, ?_, ?_⟩
  · simp only [full,List.map_append,List.prod_append]
    exact Nat.mul_dvd_mul_left _ (tail_dvd c t (fun p hp => ⟨(h p hp).1, hl.trans (h p hp).2⟩))
  · let a := ratio pre * weight l ^ t.length
    let b := ratio (pre++t)
    have hab : a ≤ b := by
      dsimp only [a,b]
      rw [show ratio (pre++t) = ratio pre * ratio t by simp [ratio]]
      exact mul_le_mul_of_nonneg_left (ratio_ge (by omega : 2 ≤ l) t (fun p hp => (h p hp).2)) (ratio_nonneg pre)
    have ha : 0 ≤ a := mul_nonneg (ratio_nonneg pre) (pow_nonneg (weight_nonneg l) _)
    have hk : (0:ℚ) ≤ ((c*(sigmaFast d - d) : ℕ) : ℚ)/d := by positivity
    apply lt_of_lt_of_le hleaf
    exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) hk) hab

theorem cover_sound (f c k lo : ℕ) (pre t : List ℕ)
    (ok : cover c f pre k lo = true) (hl : 3 ≤ lo) (ht : t.length=k)
    (hp : ∀ p ∈ t, p.Prime ∧ lo ≤ p) (hs : t.Pairwise (· < ·)) :
    ∃ d, d ∣ full c (pre++t) ∧ gap c d (ratio (pre++t)) := by
  induction f generalizing k lo pre t with
  | zero => simp [cover] at ok
  | succ f ih =>
    by_cases hg : leaf c pre k lo
    · exact leaf_sound hl ht hp hg
    cases k with
    | zero => simp [cover,hg] at ok
    | succ k =>
      have hok : (if lo.Prime then cover c f (pre++[lo]) k (lo+1) else true) = true ∧
          cover c f pre (k+1) (lo+1) = true := by simpa only [cover,if_neg hg,Bool.and_eq_true] using ok
      cases t with
      | nil => simp at ht
      | cons p t =>
        obtain ⟨hprime,hp₀⟩ := hp p (by simp)
        obtain ⟨hlt,hs'⟩ := List.pairwise_cons.mp hs
        by_cases he : p=lo
        · subst p
          have hi := ih k (lo+1) (pre++[lo]) t (by simpa [hprime] using hok.1) (by omega)
            (by simpa using ht) (fun x hx => ⟨(hp x (by simp [hx])).1,hlt x hx⟩) hs'
          simpa using hi
        · refine ih (k+1) (lo+1) pre (p::t) hok.2 (by omega) ht ?_ hs
          intro x hx
          refine ⟨(hp x hx).1, ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · have := hlt x hx; omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem certificate : cover 1 410 [] 4 3 = true ∧ cover 2 410 [] 4 3 = true := by
  decide +kernel

theorem four_prime_gap {c : ℕ} (hc : c = 1 ∨ c = 2) (ps : List ℕ) (hsize : ps.length = 4)
    (hp : ∀ p ∈ ps, p.Prime ∧ 3 ≤ p) (hs : ps.Pairwise (· < ·)) :
    ∃ d, d ∣ full c ps ∧ gap c d (ratio ps) := by
  have hok : cover c 410 [] 4 3 = true := by
    rcases hc with rfl | rfl
    · exact certificate.1
    · exact certificate.2
  simpa using cover_sound 410 c 4 3 [] ps hok le_rfl hsize hp hs

end ChowlaFour

/-! Connect the certificate to the OEIS divisor-sum equation. -/
namespace ChowlaFour
open OMA.S_oeis_a132794

private lemma sig_eq (n : ℕ) : sig n = ArithmeticFunction.sigma 1 n := by
  simp [sig, ArithmeticFunction.sigma_apply]

private lemma sig_mul {a b : ℕ} (hc : a.Coprime b) : sig (a*b) = sig a * sig b := by
  simp only [sig_eq, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc]

private lemma sig_fast_eq {d : ℕ} (hd : d ≠ 0) : sigmaFast d = sig d := by
  rw [sig_eq, ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hd]
  unfold sigmaFast
  apply Finsupp.prod_congr
  intro p hp
  exact (ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)).symm

private lemma strict_abundancy {n : ℕ} (h : 1 < n) : sig n*n.totient < n^2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p e hp he =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have hgeo := geom_sum_mul_add (p-1) (k+2)
    rw [Nat.sub_add_cancel hp.one_lt.le] at hgeo
    rw [sig_eq, ArithmeticFunction.sigma_one_apply_prime_pow hp, Nat.totient_prime_pow_succ hp]
    calc
      _ = ((∑ i ∈ Finset.range (k+2), p^i)*(p-1))*p^k := by ring
      _ < p^(k+2)*p^k := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hp.pos _)
      _ = _ := by change p^(k+2)*p^k = (p^(k+1))^2; ring
  | coprime a b ha hb hc hA hB =>
    rw [sig_mul hc, Nat.totient_mul hc, mul_pow]
    calc
      _ = (sig a*a.totient)*(sig b*b.totient) := by ring
      _ ≤ (sig a*a.totient)*b^2 := Nat.mul_le_mul_left _ (hB hb).le
      _ < a^2*b^2 := Nat.mul_lt_mul_of_pos_right (hA ha) (by positivity)

/-- Two nontrivial coprime factors provide one full extra unit in the numerator. -/
theorem sharp_abundancy (n : ℕ) (hcard : 2 ≤ n.primeFactors.card) :
    (sig n+1)*n.totient ≤ n^2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp at hcard
  | one => simp at hcard
  | prime_pow p k hp hk => simp [Nat.primeFactors_prime_pow hk.ne' hp] at hcard
  | coprime a b ha hb hc _ _ =>
    have sa := strict_abundancy ha
    have sb := strict_abundancy hb
    have ga := Nat.succ_le_of_lt (pow_pos (by omega : 0 < a) 2)
    have gb := Nat.succ_le_of_lt (pow_pos (by omega : 0 < b) 2)
    have dab : 1 ≤ (a:ℤ)*b := by exact_mod_cast (Nat.succ_le_of_lt (Nat.mul_pos (by omega : 0<a) (by omega : 0<b)))
    calc
      _ = (sig a*a.totient)*(sig b*b.totient)+(a*b).totient := by rw [sig_mul hc,Nat.totient_mul hc]; ring
      _ ≤ (a^2-1)*(b^2-1)+a*b :=
        Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (a*b).totient_le
      _ ≤ _ := by
        zify [ga,gb]
        nlinarith [sq_nonneg ((a:ℤ)-b)]

private lemma sig_divisor {d m : ℕ} (hm : 0 < m) (hd : d ∣ m) :
    sig d*m ≤ d*sig m := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hm
  have h := Nat.abundancyIndex_le_of_dvd hm.ne' hd
  change (sig d : ℚ)/d ≤ (sig m : ℚ)/m at h
  have h' := (div_le_div_iff₀ (by exact_mod_cast hd0) (by exact_mod_cast hm)).mp h
  exact_mod_cast (show (sig d : ℚ)*m ≤ d*sig m by linarith)

private lemma phi_half {s : ℕ} (he : 2 ∣ s) : 2*s.totient ≤ s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    rcases he with ⟨k,rfl⟩
    by_cases hk : k = 0
    · simp [hk]
    · rcases Nat.even_or_odd k with h | h
      · rw [Nat.totient_two_mul_of_even h]
        have := ih k (by omega) h.two_dvd
        omega
      · rw [Nat.totient_two_mul_of_odd h]
        have := k.totient_le
        omega

private lemma necessary {n : ℕ} (h : T n) :
    sig n.totient ≤ n.totient + (sig n-n) ∧
    (2 ∣ sig n-n-1 → 2*sig n.totient ≤ 2*n.totient + (sig n-n) + 1) := by
  obtain ⟨hs,he⟩ := h
  have hphi := (sig n-n-1).totient_le
  constructor
  · omega
  · intro hev
    have := phi_half hev
    omega

theorem divisor_test {n c : ℕ} (hn : 0 < n) (h : T n)
    (hc : c = 1 ∨ (c = 2 ∧ 2 ∣ sig n - n - 1)) (d : ℕ) (hd : d ∣ n.totient) :
    c*(sig d-d)*n.totient + d*n ≤ d*(sig n+(c-1)) := by
  let m := n.totient
  have hm : 0 < m := Nat.totient_pos.mpr hn
  have hl := sig_divisor hm hd
  have h₁ := Nat.mul_le_mul_left c hl
  have h₂ : c*sig m+n ≤ c*m+sig n+(c-1) := by
    have hs := h.1
    have hnec := necessary h
    dsimp [m]
    rcases hc with rfl | ⟨rfl,hh⟩
    · omega
    · have := hnec.2 hh
      omega
  have h₃ := Nat.mul_le_mul_left d h₂
  have ht : sig d - d + d = sig d := by
    apply Nat.sub_add_cancel
    unfold sig
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have h₅ := congrArg (fun v : ℕ => c*m*v) ht
  change c*(sig d-d)*m + d*n ≤ d*(sig n+(c-1))
  nlinarith only [h₁,h₃,h₅]

private lemma div_bound {n c d : ℕ} (hn : 0 < n) (h : T n) (hk : c=1 ∨ 2 ≤ n.primeFactors.card)
    (hc : c = 1 ∨ (c=2 ∧ 2 ∣ sig n-n-1)) (hd : d ∣ n.totient) :
    c*(sig d-d)*n.totient^2 + d*n*n.totient ≤ d*n^2 := by
  have h₁ := Nat.mul_le_mul_right n.totient (divisor_test hn h hc d hd)
  have hs : sig n + (c-1) ≤ sig n+1 := by rcases hc with rfl | ⟨rfl,_⟩ <;> omega
  have hs' : (sig n+(c-1))*n.totient ≤ n^2 := by
    rcases hk with rfl | hk
    · have H : 1 < n := by
        by_contra! hsmall
        have heq : n=1 := by omega
        subst n
        have hh := h.1
        norm_num [sig] at hh
      simpa using (strict_abundancy H).le
    · exact (Nat.mul_le_mul_right _ hs).trans (sharp_abundancy n hk)
  have h₂ := Nat.mul_le_mul_left d hs'
  nlinarith only [h₁,h₂]

private lemma prod_on_sort {M : Type*} [CommMonoid M] (s : Finset ℕ) (f : ℕ → M) :
    (s.sort.map f).prod = ∏ p ∈ s, f p := by
  rw [Finset.prod, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]

private lemma ratio_support {n : ℕ} (hn : 0 < n) :
    ratio n.primeFactors.sort = (n.totient : ℚ)/n := by
  let A := n.primeFactors.prod (fun p => p-1)
  let B := n.primeFactors.prod id
  have hB : 0 < B := Finset.prod_pos (fun i hi => Nat.pos_of_mem_primeFactors hi)
  have hratio : ratio n.primeFactors.sort = (A:ℚ)/(B:ℚ) := by
    rw [ratio,prod_on_sort]
    simp [A,B,weight,Finset.prod_div_distrib]
  rw [hratio]
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr hB.ne') (Nat.cast_ne_zero.mpr hn.ne')).2
  have H : A*n = n.totient*B := by
    exact (mul_comm A n).trans (Nat.totient_mul_prod_primeFactors n).symm
  exact_mod_cast H

private lemma usable_divisors {n : ℕ} (hn : 0<n) (hodd : Odd n) (h : T n) :
    ∃ c, (c=1 ∨ (c=2 ∧ 2 ∣ sig n-n-1)) ∧ (c=1 ∨ 2 ≤ n.primeFactors.card) ∧
      full c n.primeFactors.sort ∣ n.totient := by
  have divisors (c : ℕ) (hbig : c=1 → ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p) :
      full c n.primeFactors.sort ∣ n.totient := by
    rw [full,prod_on_sort,Nat.totient_eq_prod_factorization hn.ne',Finsupp.prod,
      Nat.support_factorization]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    by_cases hc : c=1
    · simp only [piece, if_pos hc]
      exact Nat.mul_dvd_mul (dvd_pow_self p (by have := hbig hc p hp; omega)) (dvd_refl _)
    · simp [piece,hc]
  by_cases hb : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p
  · exact ⟨1,Or.inl rfl,Or.inl rfl,divisors 1 (fun _ => hb)⟩
  push Not at hb
  obtain ⟨p,hp,he⟩ := hb
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpos := hprime.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
  have h1 : n.factorization p=1 := by omega
  have hd : sig p ∣ sig n := by
    have hf : (ArithmeticFunction.sigma 1 n : ℕ) = n.factorization.prod
        (fun q e => ArithmeticFunction.sigma 1 (q^e)) :=
      ArithmeticFunction.IsMultiplicative.multiplicative_factorization (ArithmeticFunction.sigma 1)
        ArithmeticFunction.isMultiplicative_sigma hn.ne'
    rw [sig_eq,sig_eq,hf,Finsupp.prod]
    have H := Finset.dvd_prod_of_mem (fun i => (ArithmeticFunction.sigma 1 (i^n.factorization i):ℕ))
        (show p ∈ n.factorization.support from hp)
    simpa [h1] using H
  have hp₂ : p≠2 := by
    rintro rfl
    exact hodd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hpo := hprime.odd_of_ne_two hp₂
  have hsp : sig p = p+1 := by
    simpa [sig_eq, Finset.sum_range_succ, add_comm] using
      ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) hprime
  have hsig : 2 ∣ sig n := dvd_trans (by rw [hsp]; obtain ⟨j,hj⟩ := hpo; omega) hd
  have hnodd := Nat.odd_iff.mp hodd
  have hlt := h.1
  have hcard : 2 ≤ n.primeFactors.card := by
    by_contra! hltcard
    have hposcard := Finset.card_pos.mpr (show n.primeFactors.Nonempty from ⟨p,hp⟩)
    obtain ⟨q,hq⟩ := Finset.card_eq_one.mp (show n.primeFactors.card=1 by omega)
    have hpq : p=q := by simpa [hq] using hp
    subst q
    have heqp : n=p := by
      calc
        n = n.factorization.prod (fun r e => r^e) := (Nat.prod_factorization_pow_eq_self hn.ne').symm
        _ = p := by rw [Finsupp.prod,Nat.support_factorization,hq,Finset.prod_singleton,h1,pow_one]
    rw [heqp,hsp] at hlt
    omega
  exact ⟨2,Or.inr ⟨rfl,by omega⟩,Or.inr hcard,divisors 2 (by norm_num)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
private theorem smaller_cert : ∀ k : Fin 4, 0 < k.val →
    cover 1 34 [] k.val 3 = true ∧ cover 2 34 [] k.val 3 = true := by decide +kernel

private lemma small_gap {c : ℕ} (hc : c=1 ∨ c=2) (ps : List ℕ) (hpos : 0 < ps.length)
    (hmax : ps.length ≤ 4) (hp : ∀ p ∈ ps, p.Prime ∧ 3≤p) (hs : ps.Pairwise (· < ·)) :
    ∃ d, d ∣ full c ps ∧ gap c d (ratio ps) := by
  by_cases h4 : ps.length=4
  · exact four_prime_gap hc ps h4 hp hs
  have hcert := smaller_cert ⟨ps.length,by omega⟩ hpos
  have hok : cover c 34 [] ps.length 3 = true := hc.elim (fun h => h ▸ hcert.1) (fun h => h ▸ hcert.2)
  simpa using cover_sound 34 c ps.length 3 [] ps hok le_rfl rfl hp hs

theorem at_least_five {n : ℕ} (ho : Odd n) (h : T n) : 5 ≤ n.primeFactors.card := by
  by_contra! hlt
  have hn : 0<n := by have := Nat.odd_iff.mp ho; omega
  have hnot : n ≠ 1 := by
    rintro rfl
    have hh := h.1
    norm_num [sig] at hh
  have hx := Nat.minFac_prime hnot
  have hm : n.minFac ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hx,n.minFac_dvd,hn.ne'⟩
  have hcard := Finset.card_pos.mpr (show n.primeFactors.Nonempty from ⟨_,hm⟩)
  obtain ⟨c,hc,hk,hfull⟩ := usable_divisors hn ho h
  have hp : ∀ p ∈ n.primeFactors.sort, p.Prime ∧ 3 ≤ p := by
    intro p hmem
    have hm : p ∈ n.primeFactors := by simpa using hmem
    have hp' := Nat.prime_of_mem_primeFactors hm
    have hp₂ : p ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hm)
    exact ⟨hp',by have := hp'.two_le; omega⟩
  have hcg : c=1 ∨ c=2 := hc.imp_right And.left
  obtain ⟨d,hd,hgap⟩ := small_gap hcg n.primeFactors.sort (by simpa using hcard)
    (by simpa using (show n.primeFactors.card ≤ 4 by omega)) hp
    n.primeFactors.sortedLT_sort.pairwise
  have hd' := hd.trans hfull
  have hdpos := Nat.pos_of_dvd_of_pos hd' (Nat.totient_pos.mpr hn)
  have hbound := div_bound hn h hk hc hd'
  rw [gap,ratio_support hn,sig_fast_eq hdpos.ne'] at hgap
  let A := c*(sig d-d)
  change 1 < (A:ℚ)/d * ((n.totient:ℚ)/n)^2 + (n.totient:ℚ)/n at hgap
  have hQ : (A:ℚ)*(n.totient:ℚ)^2 + (d:ℚ)*n*n.totient ≤ (d:ℚ)*n^2 := by exact_mod_cast hbound
  have hdq : (0:ℚ) < d := by exact_mod_cast hdpos
  have hnq : (0:ℚ) < n := by exact_mod_cast hn
  field_simp [hdq.ne',hnq.ne'] at hgap
  nlinarith only [hgap,hQ]

end ChowlaFour

namespace ChowlaFour
open OMA.S_oeis_a132794

private lemma even_sig_of_odd_exponent {n p : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hpo : Odd p) (he : Odd (n.factorization p)) : 2 ∣ sig n := by
  have hpos : 0 < n.factorization p := by have := Nat.odd_iff.mp he; omega
  have hmem : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr hpos.ne'
  have hf := ArithmeticFunction.IsMultiplicative.multiplicative_factorization
    (ArithmeticFunction.sigma 1) ArithmeticFunction.isMultiplicative_sigma hn
  have hd : sig (p ^ n.factorization p) ∣ sig n := by
    rw [sig_eq,sig_eq,hf,Finsupp.prod]
    exact Finset.dvd_prod_of_mem _ hmem
  apply dvd_trans _ hd
  rw [← even_iff_two_dvd, sig_eq, ArithmeticFunction.sigma_one_apply_prime_pow hp,
    Finset.even_sum_iff_even_card_odd]
  have hfilter : ((Finset.range (n.factorization p+1)).filter
      (fun i => Odd (p^i))) = Finset.range (n.factorization p+1) := by
    ext i
    simp [hpo.pow]
  rw [hfilter,Finset.card_range]
  obtain ⟨j,hj⟩ := he
  exact ⟨j+1,by omega⟩

private lemma largest_totient_exponent {n p : ℕ} (hn : n ≠ 0) (hm : p ∈ n.primeFactors)
    (hmax : ∀ q ∈ n.primeFactors, q ≤ p) :
    n.totient.factorization p + 1 = n.factorization p := by
  classical
  let S := n.primeFactors
  let A := S.prod (fun q => q-1)
  let B := S.prod id
  have hp := Nat.prime_of_mem_primeFactors hm
  have hAq (q : ℕ) (hq : q ∈ S) : 0 < q-1 := by
    have := (Nat.prime_of_mem_primeFactors hq).two_le
    omega
  have hA : 0 < A := Finset.prod_pos hAq
  have hB : 0 < B := Finset.prod_pos (fun i hi => Nat.pos_of_mem_primeFactors hi)
  have hdA : A.factorization p = 0 := by
    dsimp only [A]
    rw [Nat.factorization_prod_apply fun i hi => (hAq i hi).ne']
    apply Finset.sum_eq_zero
    intro q hq
    apply Nat.factorization_eq_zero_of_not_dvd
    exact Nat.not_dvd_of_pos_of_lt (hAq q hq) (by have := hmax q hq; have := hAq q hq; omega)
  have hdB : B.factorization p = 1 := by
    dsimp only [B]
    rw [Nat.factorization_prod_apply (S:=S) (g:=id) (p:=p) (fun i hi => (Nat.pos_of_mem_primeFactors hi).ne')]
    rw [Finset.sum_eq_single p]
    · simpa using hp.factorization_self
    · intro q hq hne
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact hne ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).mp hd).symm
    · intro hbad
      exact (hbad hm).elim
  have hmul : n.totient * B = A*n := (Nat.totient_mul_prod_primeFactors n).trans (Nat.mul_comm n A)
  have he := congrArg (fun t : ℕ => t.factorization p) hmul
  simp only [Nat.factorization_mul (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)).ne' hB.ne',
    Nat.factorization_mul hA.ne' hn, Finsupp.add_apply, hdB,hdA,zero_add] at he
  exact he

private lemma residual_three {n p : ℕ} (hn : 0 < n) (ho : Odd n) (h : T n)
    (hp : p ∈ n.primeFactors) : 2 < sig n-n-1 := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpn := Nat.dvd_of_mem_primeFactors hp
  have hp₂ : p ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat hpn
  have hpl : 3 ≤ p := by have := hpr.two_le; omega
  have hlt : p < n := by
    refine lt_of_le_of_ne (Nat.le_of_dvd hn hpn) ?_
    rintro rfl
    have hh := h.1
    have hh' : sig p = 1+p := by
      rw [sig_eq]
      simpa [Finset.sum_range_succ] using ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) hpr
    omega
  have hsub : ({1,p,n} : Finset ℕ) ⊆ n.divisors := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simp [Nat.mem_divisors, hn.ne', hpn]
  have hle := Finset.sum_le_sum_of_subset hsub (f := fun x : ℕ => x)
  change (∑ i ∈ ({1,p,n} : Finset ℕ), i) ≤ sig n at hle
  simp [show (1:ℕ)≠p by omega,show (1:ℕ)≠n by omega,hlt.ne] at hle
  omega

theorem residual_even {n : ℕ} (ho : Odd n) (h : T n) : 2 ∣ sig n-n-1 := by
  have hn : 0<n := by have := Nat.odd_iff.mp ho; omega
  have hn₁ : n ≠ 1 := by rintro rfl; have h' := h.1; norm_num [sig] at h'
  have hmem := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn₁,n.minFac_dvd,hn.ne'⟩
  let p := n.primeFactors.max' ⟨_,hmem⟩
  have hp : p ∈ n.primeFactors := Finset.max'_mem _ _
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpo : Odd p := hpr.odd_of_ne_two (by intro he; apply ho.not_two_dvd_nat; simpa [he] using (Nat.dvd_of_mem_primeFactors hp))
  have hex := largest_totient_exponent hn.ne' hp (fun q hq => Finset.le_max' _ _ hq)
  have hL := (Nat.totient_even (residual_three hn ho h hp)).two_dvd
  have hpn := Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have hp₂ : 2 < n := by have := hpr.two_le; have := Nat.odd_iff.mp hpo; omega
  have hme := (Nat.totient_even hp₂).two_dvd
  have heq := h.2
  have hnExp : Odd (n.factorization p) := by
    by_contra hbad
    have he : Odd (n.totient.factorization p) := by
      rw [Nat.odd_iff] at *
      omega
    have hs := even_sig_of_odd_exponent (Nat.totient_pos.mpr hn).ne' hpr hpo he
    omega
  have hs := even_sig_of_odd_exponent hn.ne' hpr hpo hnExp
  have hon := Nat.odd_iff.mp ho
  have ht := h.1
  omega

end ChowlaFour

namespace ChowlaFour

def exceptional (ps : List ℕ) : Prop :=
  ps = [3,5,7,13,17] ∨ ∃ q, ps = [3,5,17,257,q]

def exceptionalPrefix (pre : List ℕ) (k : ℕ) : Prop :=
  (k=0 ∧ pre=[3,5,7,13,17]) ∨ (k=1 ∧ pre=[3,5,17,257])

instance (pre : List ℕ) (k : ℕ) : Decidable (exceptionalPrefix pre k) := by
  unfold exceptionalPrefix
  infer_instance

private lemma prefix_complete {pre t : List ℕ} {k : ℕ}
    (h : exceptionalPrefix pre k) (ht : t.length=k) : exceptional (pre++t) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hnil := List.length_eq_zero_iff.mp ht
    exact Or.inl (by simp [hnil])
  · obtain ⟨q,hq⟩ := List.length_eq_one_iff.mp ht
    exact Or.inr ⟨q,by simp [hq]⟩

/-- Cutoffs are checked by the leaf inequality and exhaustive prime cases. -/
def fiveCut (ps : List ℕ) (lo : ℕ) : ℕ := match ps with
  | [] => 8
  | [3] => 15
  | [3,5] => 52
  | [3,5,7] => 24
  | [3,5,7,13] => 20
  | [3,5,7,17] => 36
  | [3,5,11] => 26
  | [3,5,11,17] => 42
  | [3,5,17] => 614
  | [3,5,17,23] => 65
  | [3,5,17,47] => 103
  | [3,5,17,59] => 118
  | [3,5,17,83] => 142
  | [3,5,17,107] => 160
  | [3,5,17,167] => 193
  | [3,5,17,179] => 197
  | [3,5,23] => 29
  | [3,7] => 11
  | [5] => 10
  | _ => lo

def coverFast : ℕ → List ℕ → ℕ → Bool
  | 0,pre,lo => decide (exceptionalPrefix pre 0) || decide (leaf 2 pre 0 lo)
  | k+1,pre,lo =>
    let hi := max lo (fiveCut pre lo)
    decide (exceptionalPrefix pre (k+1)) ||
      (decide (leaf 2 pre (k+1) hi) &&
       (List.range (hi-lo)).all fun j => if (lo+j).Prime then
         coverFast k (pre++[lo+j]) (lo+j+1) else true)

theorem coverFast_sound (k lo : ℕ) (pre t : List ℕ) (ok : coverFast k pre lo = true)
    (hl : 3 ≤ lo) (ht : t.length=k) (hp : ∀ p ∈ t, p.Prime ∧ lo ≤ p)
    (hs : t.Pairwise (· < ·)) :
    exceptional (pre++t) ∨ ∃ d, d ∣ full 2 (pre++t) ∧ gap 2 d (ratio (pre++t)) := by
  induction k generalizing lo pre t with
  | zero =>
    have hok : exceptionalPrefix pre 0 ∨ leaf 2 pre 0 lo := by simpa [coverFast] using ok
    exact hok.elim (fun h => Or.inl (prefix_complete h ht)) (fun h => Or.inr (leaf_sound hl ht hp h))
  | succ k ih =>
    let hi := max lo (fiveCut pre lo)
    have hhi : lo≤hi := le_max_left _ _
    have hok : exceptionalPrefix pre (k+1) ∨
        (leaf 2 pre (k+1) hi ∧ ∀ j, j<hi-lo →
          (if (lo+j).Prime then coverFast k (pre++[lo+j]) (lo+j+1) else true)=true) := by
      simpa only [coverFast,hi,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        List.all_eq_true,List.mem_range] using ok
    rcases hok with he | ⟨hleaf,hchildren⟩
    · exact Or.inl (prefix_complete he ht)
    cases t with
    | nil => simp at ht
    | cons p t =>
      obtain ⟨hp₁,hp₂⟩ := hp p (by simp)
      obtain ⟨hall,hs'⟩ := List.pairwise_cons.mp hs
      by_cases hbound : hi≤p
      · apply Or.inr
        apply leaf_sound (hl.trans hhi) ht _ hleaf
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨hp₁,hbound⟩
        · exact ⟨(hp a (by simp [ha])).1,hbound.trans (hall a ha).le⟩
      · have hj : lo+(p-lo)=p := by omega
        have h := hchildren (p-lo) (by omega)
        rw [hj,if_pos hp₁] at h
        have hi' := ih (p+1) (pre++[p]) t h (by omega) (by simpa using ht)
          (fun x hx => ⟨(hp x (by simp [hx])).1, hall x hx⟩) hs'
        simpa using hi'

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem five_certificate : coverFast 5 [] 3 = true := by decide +kernel

theorem five_alternatives (ps : List ℕ) (hk : ps.length=5)
    (hp : ∀ a ∈ ps, a.Prime ∧ 3≤a) (hs : ps.Pairwise (· < ·)) :
    exceptional ps ∨ ∃ d, d ∣ full 2 ps ∧ gap 2 d (ratio ps) := by
  simpa using coverFast_sound 5 3 [] ps five_certificate le_rfl hk hp hs

end ChowlaFour

namespace ChowlaFour
open OMA.S_oeis_a132794

private lemma sig_lower_plus {v : ℕ} (hv : 1<v) : v+1 ≤ sig v := by
  have hsub : ({1,v} : Finset ℕ) ⊆ v.divisors := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    have hv0 : v ≠ 0 := by omega
    rcases hi with hi | hi <;> simp [hi,Nat.mem_divisors,hv0]
  have h := Finset.sum_le_sum_of_subset hsub (f:=fun i : ℕ => i)
  change (∑ i ∈ ({1,v} : Finset ℕ), i) ≤ sig v at h
  simpa [show (1:ℕ)≠v by omega,add_comm] using h

private lemma fermat_mixed_arith (t w v z : ℤ) (ht : t=w*v) (hw : 2≤w)
    (hv : 3≤v) (hz : (65536*w-1)*(v+1) ≤ z) :
    (65535*(t+1))^2 < 2*(z-32768*t)*(32768*t)+(32768*t)*(65535*(t+1)) := by
  have ht2 : 2*v ≤ t := by
    nlinarith only [ht, mul_nonneg (sub_nonneg.mpr hw) (by omega : 0≤v)]
  have ht3 : 3 ≤ t := by omega
  have lower : 131072*t + 262144 ≤ 2*z+(t+1)+1 := by nlinarith only [ht,hz,ht2,hw]
  have hprod := mul_nonneg (sub_nonneg.mpr lower) (show 0 ≤ 32768*t by omega)
  nlinarith only [hprod, sq_nonneg (t+1),ht3]

private lemma fermat_power_arith (t : ℤ) (ht : 65536≤t) :
    (65535*(t+1))^2 < 2*((65536*t-1)-32768*t)*(32768*t)+(32768*t)*(65535*(t+1)) := by
  nlinarith only [sq_nonneg (t-65536),ht]

private lemma large_prime_power {q u : ℕ} (hq : q.Prime) (hlo : 257<q)
    (hpow : q=2^u+1) : 65536 ≤ 2^u := by
  by_contra! hsmall
  have hu₁ : 8 < u := by
    by_contra! h
    have hle := Nat.pow_le_pow_right (by decide : 0<2) h
    norm_num at hle
    omega
  have hu₂ : u < 16 := by
    by_contra! h
    have hle := Nat.pow_le_pow_right (by decide : 0<2) h
    norm_num at hle
    omega
  subst q
  interval_cases u <;> norm_num at hq

theorem fermat_sigma_bound {q : ℕ} (hq : q.Prime) (hlo : 257<q) :
    (65535*q)^2 < 2*(sig (32768*(q-1))-32768*(q-1))*(32768*(q-1))+
      (32768*(q-1))*(65535*q) := by
  let t := q-1
  have hqt : q=t+1 := by dsimp [t]; omega
  have htpos : 0<t := by omega
  obtain ⟨u,v,hv,ht⟩ := Nat.exists_eq_two_pow_mul_odd htpos.ne'
  let w := 2^u
  have htw : t=w*v := ht
  have hw : 2 ≤ w := by
    by_cases hu : u=0
    · have ht' : t=v := by simpa [hu] using ht
      have hqo := hq.odd_of_ne_two (by omega)
      have := Nat.odd_iff.mp hqo
      have := Nat.odd_iff.mp hv
      omega
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu
      dsimp [w]; rw [pow_succ]
      have hp : 0 < (2:ℕ)^j := by positivity
      omega
  have hp : 2^(15+u)=32768*w := by rw [pow_add]; rfl
  have hd : 32768*t = 2^(15+u)*v := by rw [hp,htw]; ring
  have hcop : (2^(15+u)).Coprime v := (Nat.coprime_two_left.mpr hv).pow_left _
  have he : sig (2^(15+u))+1 = 65536*w := by
    calc
      _ = 2^(15+u+1) := OMA.R_oeis_a132794_R1.sig2 (15+u)
      _ = 2^(15+u)*2 := pow_succ _ _
      _ = 65536*w := by rw [hp]; ring
  have hs : sig (32768*t) = sig (2^(15+u))*sig v := by rw [hd,sig_mul hcop]
  have ht0 : 1 < 32768*t := by omega
  have hsub : 32768*t ≤ sig (32768*t) := (Nat.le_succ _).trans (sig_lower_plus ht0)
  change (65535*q)^2 < 2*(sig (32768*t)-32768*t)*(32768*t)+(32768*t)*(65535*q)
  rw [hqt]
  zify [hsub]
  by_cases hv1 : v=1
  · have htw' : t=2^u := by simpa [hv1] using ht
    have hlarge := large_prime_power hq hlo (hqt.trans (by rw [htw']))
    have hz : sig (32768*t)+1 = 65536*t := by
      have hOne : sig 1=1 := by norm_num [sig]
      rw [hs,hv1,hOne,mul_one]
      simpa [w,htw'] using he
    have hz' : (sig (32768*t) : ℤ) = 65536*t-1 := by omega
    rw [hz']
    apply fermat_power_arith
    exact_mod_cast (htw' ▸ hlarge : 65536 ≤ t)
  · have hv3 : 3 ≤ v := by have := Nat.odd_iff.mp hv; omega
    have hz := Nat.mul_le_mul_left (sig (2^(15+u))) (sig_lower_plus (by omega : 1<v))
    rw [← hs] at hz
    have he' : (sig (2^(15+u)) : ℤ) = 65536*w-1 := by omega
    apply fermat_mixed_arith _ w v
    · exact_mod_cast htw
    · exact_mod_cast hw
    · exact_mod_cast hv3
    · zify at hz
      rwa [he'] at hz

end ChowlaFour

namespace ChowlaFour
open OMA.S_oeis_a132794

private lemma totient_five_product {n : ℕ} (hn : n ≠ 0) :
    n.totient = full 2 n.primeFactors.sort *
      (n.primeFactors.prod fun p => p^(n.factorization p-1)) := by
  rw [Nat.totient_eq_prod_factorization hn,Finsupp.prod,Nat.support_factorization,
    Finset.prod_mul_distrib,full,prod_on_sort]
  simp [piece,mul_comm]

private lemma no_odd_gap {n d : ℕ} (hn : 0<n) (ho : Odd n) (h : T n)
    (hc : 2≤n.primeFactors.card) (hd : d ∣ n.totient) :
    ¬gap 2 d (ratio n.primeFactors.sort) := by
  intro hg
  have hdpos := Nat.pos_of_dvd_of_pos hd (Nat.totient_pos.mpr hn)
  have hb := div_bound (c:=2) hn h (Or.inr hc) (Or.inr ⟨rfl,residual_even ho h⟩) hd
  rw [gap,ratio_support hn,sig_fast_eq hdpos.ne'] at hg
  let A := 2*(sig d-d)
  change 1 < (A:ℚ)/d * ((n.totient:ℚ)/n)^2 + (n.totient:ℚ)/n at hg
  have hQ : (A:ℚ)*(n.totient:ℚ)^2 + (d:ℚ)*n*n.totient ≤ (d:ℚ)*n^2 := by exact_mod_cast hb
  have hdq : (0:ℚ) < d := by exact_mod_cast hdpos
  have hnq : (0:ℚ) < n := by exact_mod_cast hn
  field_simp [hdq.ne',hnq.ne'] at hg
  nlinarith only [hg,hQ]

private lemma fermat_list_gap {q : ℕ} (hq : q.Prime) (hl : 257<q) :
    gap 2 (32768*(q-1)) (ratio [3,5,17,257,q]) := by
  let D := 32768*(q-1)
  let B := 65535*q
  have hd : 0<D := by dsimp [D]; omega
  have hb : 0<B := by dsimp [B]; omega
  have ha : ratio [3,5,17,257] = 32768/65535 := by decide +kernel
  have hrs : ratio [3,5,17,257,q] = ratio [3,5,17,257]*weight q := by
    change ratio ([3,5,17,257]++[q]) = _
    simp [ratio,mul_assoc]
  have hq0 : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hr : ratio [3,5,17,257,q] = (D:ℚ)/B := by
    rw [hrs,ha,weight]
    dsimp only [D,B]
    push_cast
    field_simp
  have he := fermat_sigma_bound hq hl
  have he' : (B:ℚ)^2 < 2*((sig D-D:ℕ):ℚ)*D+(D:ℚ)*B := by exact_mod_cast he
  change gap 2 D _
  rw [gap, sig_fast_eq hd.ne',hr]
  have hdq : (0:ℚ)<D := by exact_mod_cast hd
  have hbq : (0:ℚ)<B := by exact_mod_cast hb
  push_cast
  field_simp [hdq.ne',hbq.ne']
  nlinarith only [he',mul_lt_mul_of_pos_right he' hdq]

private lemma fixed_gaps (p : ℕ) (hm : p ∈ ([3,5,7,13,17] : List ℕ)) :
    gap 2 (full 2 [3,5,7,13,17]*p) (ratio [3,5,7,13,17]) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private lemma fixed_impossible {n : ℕ} (hn : 0<n) (ho : Odd n) (h : T n)
    (hc : 2≤n.primeFactors.card) (hs : n.primeFactors.sort=[3,5,7,13,17]) : False := by
  classical
  by_cases hex : ∃ p ∈ n.primeFactors, 2≤n.factorization p
  · obtain ⟨p,hp,he⟩ := hex
    have hpow : p ∣ p^(n.factorization p-1) := dvd_pow_self p (by omega)
    have hp' := hpow.trans (Finset.dvd_prod_of_mem (fun q => q^(n.factorization q-1)) hp)
    have hd : full 2 n.primeFactors.sort*p ∣ n.totient := by
      rw [totient_five_product hn.ne']
      exact Nat.mul_dvd_mul_left _ hp'
    apply no_odd_gap hn ho h hc hd
    have hm : p ∈ n.primeFactors.sort := by simpa using hp
    rw [hs] at hm ⊢
    exact fixed_gaps p hm
  · have hrad : n = n.primeFactors.prod id := by
      calc n = (n.primeFactors.prod fun p => p^(n.factorization p)) := Nat.prod_primeFactors_pow_factorization hn.ne'
           _ = n.primeFactors.prod id := ?_
      apply Finset.prod_congr rfl
      intro p hp
      have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
      have H : ¬2≤n.factorization p := fun he => hex ⟨p,hp,he⟩
      simp [show n.factorization p=1 by omega]
    have heq : n=23205 := by
      calc n = n.primeFactors.prod id := hrad
           _ = (n.primeFactors.sort.map id).prod := (prod_on_sort _ _).symm
           _ = 23205 := by rw [hs]; decide
    subst n
    have hnec := (necessary h).2 (residual_even ho h)
    have ht : (23205:ℕ).totient=9216 := by
      rw [Nat.totient_eq_prod_factorization (by decide : (23205:ℕ)≠0)]
      decide +kernel
    rw [ht,← sig_fast_eq (by decide : (9216:ℕ)≠0),← sig_fast_eq (by decide : (23205:ℕ)≠0)] at hnec
    have hno : ¬(2*sigmaFast 9216 ≤ 2*9216+(sigmaFast 23205-23205)+1) := by decide +kernel
    exact hno hnec

theorem at_least_six {n : ℕ} (ho : Odd n) (h : T n) : 6 ≤ n.primeFactors.card := by
  by_contra! hlt
  have h₅ := at_least_five ho h
  have hk : n.primeFactors.card=5 := by omega
  have h₂ : 2≤n.primeFactors.card := by omega
  have hn : 0<n := by have := Nat.odd_iff.mp ho; omega
  have hp : ∀ p ∈ n.primeFactors.sort, p.Prime ∧ 3≤p := by
    intro p hm
    have hmem : p ∈ n.primeFactors := by simpa using hm
    have hpr := Nat.prime_of_mem_primeFactors hmem
    have hp₂ : p≠2 := by rintro rfl; exact ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hmem)
    exact ⟨hpr,by have := hpr.two_le; omega⟩
  have hs := n.primeFactors.sortedLT_sort.pairwise
  have hfull : full 2 n.primeFactors.sort ∣ n.totient := by
    rw [totient_five_product hn.ne']
    exact dvd_mul_right _ _
  rcases five_alternatives n.primeFactors.sort (by simpa using hk) hp hs with
    (hfix | ⟨q,hq⟩) | ⟨d,hd,hg⟩
  · exact fixed_impossible hn ho h h₂ hfix
  · have hprime := (hp q (by rw [hq]; simp)).1
    rw [hq] at hs hfull
    have hlast : 257<q := by simp [List.pairwise_cons] at hs; omega
    have hD : full 2 [3,5,17,257,q] = 32768*(q-1) := by simp [full,piece]; ring
    rw [hD] at hfull
    apply no_odd_gap hn ho h h₂ hfull
    rw [hq]
    exact fermat_list_gap hprime hlast
  · exact no_odd_gap hn ho h h₂ (hd.trans hfull) hg

end ChowlaFour

theorem OMA.solution : OMA.R_oeis_a132794_R1_H1_R2.H1 := by
  intro n ho hcard h
  have := ChowlaFour.at_least_six ho h
  omega

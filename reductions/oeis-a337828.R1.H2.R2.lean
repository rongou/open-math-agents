import OMAReductions.R_oeis_a337828_R1

-- Reduction oeis-a337828.R1.H2.R2 of step oeis-a337828.R1.H2
-- Credit: @zainhash

namespace OMA.R_oeis_a337828_R1_H2_R2

open OMA.S_oeis_a337828

/-!
Suppose u = (k-1)/4 and both u and k divide 9^u+1. Write R(a) for
the order of -9 modulo a. Let p^m be the full p-part of k and r=k/p^m.
This reduction retains the order D=R(k) of the entire product.

The lemma lower_bounds excludes p up to 100000000 and, independently,
k up to 625000000000000000000, without using any of the new hypotheses.
It uses strong induction along the prime factors of the orders and a
finite gcd certificate. The remaining cases are a pure power, two factors
that are 1 modulo 4D, and a composite cofactor for which R(r) does not
divide r-1. The required witnesses use exponents at most (q-1)/4.
The local_test lemma explains this reduction in the exponent. The bounds
on geometric sums appear in large_geometric and single_power, those on
the two mixed cases in pair_plus and full_loss. When s is a prime power,
small_pair restricts the two smallest possible sums of the parameters.

A disproof of the original A337828 assertion with squarefree k (PR 251993)
does not settle this repeated-prime step.
-/

-- In each case the desired obstruction is a prime divisor q of the index u
-- failing the local test with exponent gcd(u/q,(q-1)/4).
-- The pure power case requires a large primitive factor for each prime index.
def H1 : Prop := ∀ p m u d : ℕ, p.Prime → 100000000 < p → p%480=101 →
    17 ≤ m → (∀ j : ℕ, j ∣ m → j%8=1) → p^m=4*u+1 → u%120=25 →
    d=orderOf (-(9 : ZMod p)) → 505 ≤ d → 4*d ∣ p-1 → d ∣ u → p^m ∣ 9^d+1 →
    (∀ l a : ℕ, l.Prime → m=a*l → ∃ t : ℕ, t.Prime ∧ t ∣ u ∧
      25000000 < t ∧ l ∣ t-1 ∧ t ∣ ∑ i ∈ Finset.range l, (p^a)^i) →
    (∀ l a t j : ℕ, l.Prime → m=a*l → t.Prime →
      let G := ∑ i ∈ Finset.range l, (p^a)^i
      (G=t^j → 8081 ≤ l ∧ 68 ≤ j ∧ 67*(l-1) < 8*j*orderOf (-(9 : ZMod t))) ∧
      (∀ R : ℕ, 0 < j → G=t^j*R → R*l ≡ R^2 [MOD orderOf (-(9 : ZMod t))])) →
    ∃ q : ℕ, q.Prime ∧ q ∣ u ∧ ¬ q ∣ 9^(Nat.gcd (u/q) ((q-1)/4))+1

-- Both factors are 1 modulo 4D. The parameters a,b give a search
-- over divisor pairs of the single number 9^D+1 at any fixed order.
def H2 : Prop := ∀ p m r d D s a b : ℕ, p.Prime → 100000000 < p →
    2 ≤ m → p.Coprime r → 62500 < r → (r.Prime ∨ 25000000 < r) →
    d=orderOf (-(9 : ZMod p)) → D=orderOf (-(9 : ZMod (p^m*r))) →
    505 ≤ d → d ∣ D → 4*d ∣ p-1 → p^m ∣ 9^d+1 →
    0 < a → 0 < b → p^m=4*D*a+1 → r=4*D*b+1 →
    s=4*D*a*b+a+b → 25 ≤ a+b → 24 ≤ a*b → 96*D+25 ≤ s →
    (6 ∣ a ∨ 6 ∣ b) → D*s%120=25 → p^m*r*s.minFac ∣ 9^D+1 →
    (∀ t j R : ℕ, t.Prime → 0 < j → s=t^j*R →
      R*(a+b) ≡ R^2 [MOD 4*orderOf (-(9 : ZMod t))]) →
    (∀ t j : ℕ, t.Prime → s=t^j → a+b < 49 →
      a+b=25 ∧ a*b=156 ∧ t=5 ∧ j%96=6 ∧ 5 ≤ m ∧ ¬2 ∣ m ∧ ¬3 ∣ m) →
    ((∃ j : ℕ, D*s=5^j) → ¬∃ c : ℕ, p^(m-2)*r=c^2+1) →
    ∃ q : ℕ, q.Prime ∧ q ∣ D*s ∧ ¬ q ∣ 9^(Nat.gcd (D*s/q) ((q-1)/4))+1

-- The order at r fails to divide r-1. This case needs a composite
-- cofactor above the table and a larger gap between the two orders.
def H3 : Prop := ∀ p m r d D s : ℕ, p.Prime → 100000000 < p →
    2 ≤ m → p.Coprime r → 25000000 < r → ¬r.Prime →
    d=orderOf (-(9 : ZMod p)) → D=orderOf (-(9 : ZMod (p^m*r))) →
    505 ≤ d → d ∣ D → 5*d ≤ D → 4*d ∣ p-1 → 4*d ∣ r-1 → p^m ∣ 9^d+1 →
    ¬ orderOf (-(9 : ZMod r)) ∣ r-1 → 64*D ∣ (p-1)*r.totient →
    16*(p+1)*p^(m-2) < s → 288*(p+1) < s →
    (448*(p+1) < s ∨ (m=2 ∧ p%96=5 ∧ 4*d=p-1 ∧ D=d*orderOf (-(9 : ZMod r)))) →
    p^m*r=4*(D*s)+1 → D*s%120=25 →
    p^m*r*s.minFac ∣ 9^D+1 →
    ((∃ j : ℕ, D*s=5^j) → ¬∃ c : ℕ, p^(m-2)*r=c^2+1) →
    ∃ q : ℕ, q.Prime ∧ q ∣ D*s ∧ ¬ q ∣ 9^(Nat.gcd (D*s/q) ((q-1)/4))+1

/-! Orders and residue classes -/

theorem odvd {u v : ℕ} (hu : Odd u) (h : v ∣ u) : Odd v := by
  rw [Nat.odd_iff] at hu ⊢
  by_contra hn
  have h2 : 2 ∣ v := by omega
  have := h2.trans h
  omega

theorem pos_factor {n m : ℕ} (hd : n ∣ m) (hm : m ≠ 0) : 0 < n := by
  by_contra! hn
  have : n = 0 := by omega
  simp [this, hm] at hd

theorem rank_iff {n a : ℕ} (ho : Odd n) :
    orderOf (-(9 : ZMod a)) ∣ n ↔ a ∣ 9^n + 1 := by
  rw [orderOf_dvd_iff_pow_eq_one, ho.neg_pow, ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · intro h
    linear_combination -h
  · intro h
    linear_combination -h

theorem rank_shorten {u a : ℕ} (ho : Odd u) (ha : a ∣ 9^u + 1) :
    a ∣ 9^(orderOf (-(9 : ZMod a))) + 1 :=
  (rank_iff (odvd ho ((rank_iff ho).mpr ha))).mp (dvd_refl _)

theorem rank_trans {u a b : ℕ} (ho : Odd u) (ha : a ∣ 9^u + 1)
    (hba : b ∣ a) : orderOf (-(9 : ZMod b)) ∣ orderOf (-(9 : ZMod a)) :=
  (rank_iff (odvd ho ((rank_iff ho).mpr ha))).mpr (hba.trans (rank_shorten ho ha))

theorem rank_phi {u a : ℕ} (ho : Odd u) (ha : a ∣ 9^u + 1) :
    orderOf (-(9 : ZMod a)) ∣ a.totient := by
  have hu : u ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have co : Nat.Coprime 9 a := by
    have co' : Nat.Coprime (9^u+1) (9^u) := by simp
    exact (co'.symm.of_dvd_left (dvd_pow_self 9 hu)).of_dvd_right ha
  have pow9 : (9 : ZMod a) ^ a.totient = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient co)
  have rr : orderOf (-(9 : ZMod a)) ∣ 2 * a.totient := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, neg_sq, ← pow_mul, mul_comm, pow_mul, pow9, one_pow]
  have hodd := Nat.odd_iff.mp (odvd ho ((rank_iff ho).mpr ha))
  have c : Nat.Coprime (orderOf (-(9 : ZMod a))) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  exact c.dvd_of_dvd_mul_left rr

theorem prime_four {q u : ℕ} (hq : q.Prime) (hodd : Odd q)
    (hd : q ∣ 9^u+1) : 4 ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have h := (ZMod.natCast_eq_zero_iff _ q).mpr hd
  push_cast at h
  have he : ((3:ZMod q)^u)^2 = -1 := by
    rw [← pow_mul, mul_comm, pow_mul, show (3:ZMod q)^2=9 by norm_num]
    linear_combination h
  have := ZMod.mod_four_ne_three_of_sq_eq_neg_one he
  have := Nat.odd_iff.mp hodd
  omega

theorem four_phi {a u : ℕ} (h : 1 < a) (ho : Odd a) (hd : a ∣ 9^u+1) :
    4 ∣ a.totient := by
  have q := Nat.minFac_prime (show a ≠ 1 by omega)
  have f := Nat.minFac_dvd a
  have s := prime_four q (odvd ho f) (f.trans hd)
  rw [← Nat.totient_prime q] at s
  exact s.trans (Nat.totient_dvd_of_dvd f)

theorem coprime_four {a : ℕ} (ha : Odd a) : Nat.Coprime 4 a := by
  have := Nat.odd_iff.mp ha
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬ 2 ∣ a by omega)).pow_left 2

theorem prime_rank {p u : ℕ} (hp : p.Prime) (hop : Odd p) (hu : Odd u)
    (hd : p ∣ 9^u+1) : 4 * orderOf (-(9 : ZMod p)) ∣ p-1 := by
  have h := rank_phi hu hd
  rw [Nat.totient_prime hp] at h
  exact (coprime_four (odvd hu ((rank_iff hu).mpr hd))).mul_dvd_of_dvd_of_dvd
    (prime_four hp hop hd) h

-- The square root of minus one and reciprocity follow the approach of
-- @Pixelstorm44 in reductions/oeis-a337828.R1.lean.
private theorem prime_class {p u : ℕ} (hp : p.Prime) (ho : Odd p) (hu : Odd u)
    (h : p ∣ 9^u + 1) : p%24=1 ∨ p%24=5 := by
  let : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff _ p).2 h
  push_cast at hz
  have hs : (3 : ZMod p)^(2*u) = -1 := by
    rw [pow_mul, show (3 : ZMod p)^2 = 9 by norm_num]
    linear_combination hz
  have h4 : p%4=1 := by
    have hi : ((3 : ZMod p)^u)^2 = -1 := by rw [← pow_mul, mul_comm u, hs]
    have hnf := ZMod.mod_four_ne_three_of_sq_eq_neg_one hi
    have := Nat.odd_iff.mp ho
    omega
  have h3 : p%3 ≠ 0 := by
    intro bad
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero bad)
    omega
  have hn : (1 : ZMod p) ≠ -1 := by
    intro bad
    have ht : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination bad
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ p).mp ht)
    have := hp.two_le
    omega
  have hq := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) h4 (by decide)
  have hv := legendreSym.eq_pow p 3
  norm_num only [Nat.cast_ofNat] at hq
  rw [← hq] at hv
  push_cast at hv
  have hsign : (legendreSym 3 p : ZMod p)^u = (-1 : ZMod p)^(p/4) := by
    rw [hv, ← pow_mul, show p/2*u = 2*u*(p/4) by
      rw [show p/2 = 2*(p/4) by omega]; ring, pow_mul, hs]
  by_cases hc : p%3=1
  · have hl : legendreSym 3 p = 1 := by
      change quadraticChar (ZMod 3) ((p : ℤ) : ZMod 3) = 1
      rw [Int.cast_natCast, ← ZMod.natCast_mod, hc]
      decide
    left
    by_contra bad
    have ho4 : Odd (p/4) := Nat.odd_iff.mpr (by omega)
    rw [hl, Int.cast_one, one_pow, ho4.neg_one_pow] at hsign
    exact hn hsign
  · have hc2 : p%3=2 := by omega
    have hl : legendreSym 3 p = -1 := by
      change quadraticChar (ZMod 3) ((p : ℤ) : ZMod 3) = -1
      rw [Int.cast_natCast, ← ZMod.natCast_mod, hc2]
      decide
    right
    by_contra bad
    have he4 : Even (p/4) := Nat.even_iff.mpr (by omega)
    rw [hl, Int.cast_neg, Int.cast_one, hu.neg_one_pow, he4.neg_one_pow] at hsign
    exact hn hsign.symm

theorem divisor_class {a u : ℕ} (ha : Odd a) (hu : Odd u) (h : a ∣ 9^u + 1) :
    a%24=1 ∨ a%24=5 := by
  induction a using induction_on_primes with
  | zero => have := Nat.odd_iff.mp ha; omega
  | one => decide
  | prime_mul p n hp ih =>
    obtain ⟨hop, hon⟩ := Nat.odd_mul.mp ha
    have cp := prime_class hp hop hu ((Nat.dvd_mul_right p n).trans h)
    have cn := ih hon ((Nat.dvd_mul_left n p).trans h)
    rw [Nat.mul_mod]
    rcases cp with h₁|h₁ <;> rcases cn with h₂|h₂ <;> rw [h₁, h₂] <;> decide

theorem rank_square {u p : ℕ} (hu : Odd u) (hp : p.Prime)
    (hop : Odd p) (cp : u.Coprime p) (hs : p^2 ∣ 9^u + 1) :
    4 * orderOf (-(9 : ZMod (p^2))) ∣ p - 1 := by
  have dr := (rank_iff hu).mpr hs
  have h := rank_phi hu hs
  rw [Nat.totient_prime_pow_succ hp 1, pow_one] at h
  have hd := (cp.of_dvd_left dr).dvd_of_dvd_mul_left h
  have h4 := prime_four hp hop ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hs)
  exact (coprime_four (odvd hu dr)).mul_dvd_of_dvd_of_dvd h4 hd

theorem first_extra {u D s : ℕ} (hu : Odd u) (hu9 : u ∣ 9^u+1)
    (hs : 1 < s) (e : u = D*s) : s.minFac ∣ 9^D+1 := by
  have hp := Nat.minFac_prime (show s ≠ 1 by omega)
  have hd : s.minFac ∣ u := by rw [e]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd s) D
  have h9 := hd.trans hu9
  have hh := rank_phi hu h9
  rw [Nat.totient_prime hp] at hh
  have hcop : s.Coprime (s.minFac-1) :=
    Nat.coprime_of_lt_minFac (by have := hp.two_le; omega) (by have := hp.two_le; omega)
  have hv := (rank_iff hu).mpr h9
  rw [e] at hv
  have hD : D ∣ u := ⟨s, e⟩
  exact (rank_iff (odvd hu hD)).mp ((hcop.symm.of_dvd_left hh).dvd_of_dvd_mul_right hv)

/-! The first five possible odd primes through 62500 -/

-- Each prime divisor of a rank is smaller than the prime giving that rank.
-- The following two finite sets certify the resulting induction.

private theorem table_mem {q : ℕ} :
    q ∈ ([5,101,1181,3001,8501] : List ℕ) ↔ q=5 ∨ q=101 ∨ q=1181 ∨ q=3001 ∨ q=8501 := by
  simp

private theorem table_products :
    (([1,5,25,101,125,505,625,1181,2525,3001,3125,5905,8501,10201,12625,15005] : List ℕ).all fun d => ([5,101,1181,3001,8501] : List ℕ).all fun p =>
      decide (p*d ≤ 15624 → p*d ∈ ([1,5,25,101,125,505,625,1181,2525,3001,3125,5905,8501,10201,12625,15005] : List ℕ))) = true := by
  decide +kernel

private theorem table_supported {d : ℕ} (ne : d ≠ 0) (b : d ≤ 15624)
    (h : ∀ p : ℕ, p.Prime → p ∣ d → p ∈ ([5,101,1181,3001,8501] : List ℕ)) : d ∈ ([1,5,25,101,125,505,625,1181,2525,3001,3125,5905,8501,10201,12625,15005] : List ℕ) := by
  induction d using induction_on_primes with
  | zero => contradiction
  | one => decide
  | prime_mul p n hp ih =>
    have nn : n ≠ 0 := fun hz => ne (by rw [hz, mul_zero])
    have ln := Nat.le_of_dvd (Nat.pos_of_ne_zero ne) (Nat.dvd_mul_left n p)
    have hn := ih nn (by omega) (fun q hq hd => h q hq (hd.trans (Nat.dvd_mul_left n p)))
    have row := List.all_eq_true.mp table_products n hn
    exact (of_decide_eq_true
      (List.all_eq_true.mp row p (h p hp (Nat.dvd_mul_right p n)))) b

-- For each allowed rank d above five scan only the progression q = 4dt+1.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
private theorem table_scan :
    (([1,5,25,101,125,505,625,1181,2525,3001,3125,5905,8501,10201,12625,15005] : List ℕ).all fun d =>
      if d ≤ 5 then true else
      (List.range (15624 / d)).all fun i =>
        decide (4*d*(i+1)+1 ∣ 9^d+1 → 4*d*(i+1)+1 ∈ ([5,101,1181,3001,8501] : List ℕ))) = true := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem table_extract {q d : ℕ} (hq : q.Prime) (oq : Odd q) (b : q ≤ 62500)
    (hd : d ∈ ([1,5,25,101,125,505,625,1181,2525,3001,3125,5905,8501,10201,12625,15005] : List ℕ)) (hr : 4*d ∣ q-1) (hv : q ∣ 9^d+1) : q ∈ ([5,101,1181,3001,8501] : List ℕ) := by
  have hq2 := hq.two_le
  by_cases hs : d ≤ 5
  · have dd : d=1 ∨ d=5 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    have hc : q ∣ 2*5*5*1181 := by
      rcases dd with rfl|rfl <;> exact hv.trans (by decide)
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
      Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hq (by decide +kernel : Nat.Prime 1181)] at hc
    have := Nat.odd_iff.mp oq
    apply table_mem.mpr
    omega
  have row := List.all_eq_true.mp table_scan d hd
  rw [if_neg hs] at row
  obtain ⟨t, ht⟩ := hr
  have tpos : 0 < t := by
    by_contra! bad
    rw [show t=0 by omega, mul_zero] at ht
    omega
  have tbound : t ≤ 15624/d := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
    rw [mul_comm]
    rw [mul_assoc] at ht
    omega
  have hit := of_decide_eq_true
    (List.all_eq_true.mp row (t-1) (List.mem_range.mpr (by omega)))
  rw [Nat.sub_add_cancel tpos, show 4*d*t+1=q by omega] at hit
  exact hit hv

theorem small_support {u q : ℕ} (ou : Odd u) (su : u ∣ 9^u+1)
    (hq : q.Prime) (oq : Odd q) (dq : q ∣ 9^u+1) (b : q ≤ 62500) :
    q=5 ∨ q=101 ∨ q=1181 ∨ q=3001 ∨ q=8501 := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    have hu := (rank_iff ou).mpr dq
    have hr := prime_rank hq oq ou dq
    have hp := hq.two_le
    have he := Nat.le_of_dvd (by omega : 0 < q-1) hr
    have hn : 0 < orderOf (-(9 : ZMod q)) := pos_factor hu (by have := Nat.odd_iff.mp ou; omega)
    apply table_mem.mp
    refine table_extract hq oq b (table_supported hn.ne' (by omega) ?_) hr (rank_shorten ou dq)
    intro t ht td
    have hle := Nat.le_of_dvd hn td
    have tu := td.trans hu
    exact table_mem.mpr (ih t (by omega) ht (odvd ou tu) (tu.trans su) (by omega))

theorem cofactor_residue {p r u : ℕ} (hu : Odd u) (hp : Odd p)
    (e : p^2*r=4*u+1) (prog : (p^2*r)%240=101)
    (hh : p^2*r ∣ 9^u+1) : r%24=5 ∧ ¬5 ∣ r := by
  have kk : Odd (p^2*r) := Nat.odd_iff.mpr (by omega)
  have hp' := (dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) r)
  have n5 : ¬5 ∣ r := fun h => by have := dvd_mul_of_dvd_right h (p^2); omega
  have hk : (p^2*r)%24=5 := by omega
  rw [Nat.mul_mod, Nat.pow_mod] at hk
  have hp1 : (p%24)^2 % 24 = 1 := by
    rcases divisor_class hp hu (hp'.trans hh) with h|h <;> rw [h] <;> decide
  rw [hp1,one_mul,Nat.mod_mod] at hk
  exact ⟨hk,n5⟩

theorem big_repeated {u p : ℕ} (ho : Odd u) (su : u ∣ 9^u+1)
    (hp : p.Prime) (op : Odd p) (sp : p^2 ∣ 9^u+1)
    (hw : 3^(p-1) ≡ 1 [MOD p^2]) : 62500 < p := by
  by_contra! h
  have dd := (dvd_pow_self p (by decide : 2 ≠ 0)).trans sp
  rcases small_support ho su hp op dd h with rfl|rfl|rfl|rfl|rfl <;>
    revert hw <;> decide +kernel

/-! Factorization certificates at small orders -/

-- Lucas certificates for the prime factors at orders 101 and 125.
-- The modular power computations use f digits in base 32.
theorem rankMod_spec (m a f n : ℕ) (h : n < 32^f) :
    (fun m a : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ g x => ((g (x/32))^32 * a^(x%32)) % m)) m a f n ≡ a^n [MOD m] := by
  induction f generalizing n with
  | zero =>
    rw [pow_zero] at h
    rw [show n = 0 by omega, pow_zero]
    exact Nat.ModEq.rfl
  | succ f ih =>
    rw [pow_succ] at h
    have hz := ((ih (n/32) (by omega)).pow 32).mul_right (a^(n%32))
    rw [← pow_mul, ← pow_add, show n/32*32+n%32=n by omega] at hz
    exact (Nat.mod_modEq _ _).trans hz

theorem rankMod_one (m a f n : ℕ) (h : n < 32^f) :
    (a : ZMod m)^n = 1 ↔ (fun m a : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ g x => ((g (x/32))^32 * a^(x%32)) % m)) m a f n % m = 1 % m := by
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod m), ZMod.natCast_eq_natCast_iff]
  change a^n % m = 1 % m ↔ (fun m a : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ g x => ((g (x/32))^32 * a^(x%32)) % m)) m a f n % m = 1 % m
  rw [show (fun m a : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ g x => ((g (x/32))^32 * a^(x%32)) % m)) m a f n % m = a^n % m from rankMod_spec m a f n h]

theorem rankCons {p : ℕ} {L : List ℕ} (hp : p.Prime)
    (hL : ∀ q ∈ L, Nat.Prime q) : ∀ q ∈ p :: L, Nat.Prime q := by
  intro q hq
  rcases List.mem_cons.mp hq with h|h
  · exact h.symm ▸ hp
  · exact hL q h

theorem rankNil : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by simp

theorem rankLucas (p a f : ℕ) (L : List ℕ)
    (hL : ∀ q ∈ L, Nat.Prime q) (hp : p - 1 = L.prod) (hf : p-1 < 32^f)
    (ha : (fun m a : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ g x => ((g (x/32))^32 * a^(x%32)) % m)) p a f (p-1) % p = 1 % p)
    (hb : ∀ q ∈ L, (fun m a : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ g x => ((g (x/32))^32 * a^(x%32)) % m)) p a f ((p-1)/q) % p ≠ 1 % p) : p.Prime := by
  apply lucas_primality p (a : ZMod p) ((rankMod_one p a f _ hf).mpr ha)
  intro q hq hd hw
  rw [hp] at hd
  have hmem := mem_list_primes_of_dvd_prod hq.prime (fun t ht => (hL t ht).prime) hd
  apply hb q hmem
  exact (rankMod_one p a f _ (lt_of_le_of_lt (Nat.div_le_self _ q) hf)).mp hw

theorem rankExclude (d p : ℕ) (L : List ℕ)
    (hL : ∀ q ∈ L, Nat.Prime q) (hn : 9^d+1 = L.prod)
    (hb : ∀ q ∈ L, q ≠ 5 → ¬ q^2 ∣ 9^d+1)
    (hp : p.Prime) (p5 : p ≠ 5) (hdiv : p^2 ∣ 9^d+1) : False := by
  have hd := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdiv
  rw [hn] at hd
  have hmem := mem_list_primes_of_dvd_prod hp.prime (fun t ht => (hL t ht).prime) hd
  exact hb p hmem p5 hdiv

theorem byCert (p a f : ℕ) (L : List ℕ) (hL : ∀ q ∈ L, Nat.Prime q)
    (h : (fun (p a f : ℕ) (L : List ℕ) =>
      decide (p-1 = L.prod) && decide (p-1 < 32^f) &&
      decide ((fun m a : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ g x => ((g (x/32))^32 * a^(x%32)) % m)) p a f (p-1) % p = 1 % p) &&
      L.all (fun q => decide ((fun m a : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ g x => ((g (x/32))^32 * a^(x%32)) % m)) p a f ((p-1)/q) % p ≠ 1 % p))) p a f L) : p.Prime := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact rankLucas p a f L hL h.1.1.1 h.1.1.2 h.1.2 h.2

set_option maxRecDepth 10000 in
theorem rankP2 : Nat.Prime 2 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP5 : Nat.Prime 5 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP3 : Nat.Prime 3 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP43 : Nat.Prime 43 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP101 : Nat.Prime 101 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP1427 : Nat.Prime 1427 := by
  have h : ∀ i : Fin 38, 2 ≤ i.val → ¬ i.val ∣ 1427 := by decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro m hm hle
  exact h ⟨m, lt_of_le_of_lt hle (by decide +kernel)⟩ hm

set_option maxRecDepth 10000 in
theorem rankP1189912513 : Nat.Prime 1189912513 := by
  refine byCert _ 5 7 [2, 2, 2, 2, 2, 2, 3, 43, 101, 1427]
    (rankCons rankP2 (rankCons rankP2 (rankCons rankP2 (rankCons rankP2 (rankCons rankP2 (rankCons rankP2 (rankCons rankP3 (rankCons rankP43 (rankCons rankP101 (rankCons rankP1427 rankNil)))))))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP7 : Nat.Prime 7 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP37 : Nat.Prime 37 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP2521 : Nat.Prime 2521 := by
  have h : ∀ i : Fin 51, 2 ≤ i.val → ¬ i.val ∣ 2521 := by decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro m hm hle
  exact h ⟨m, lt_of_le_of_lt hle (by decide +kernel)⟩ hm

set_option maxRecDepth 10000 in
theorem rankP613 : Nat.Prime 613 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP263591 : Nat.Prime 263591 := by
  refine byCert _ 17 4 [2, 5, 43, 613]
    (rankCons rankP2 (rankCons rankP5 (rankCons rankP43 (rankCons rankP613 rankNil)))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP69531972955397 : Nat.Prime 69531972955397 := by
  refine byCert _ 2 10 [2, 2, 7, 37, 101, 2521, 263591]
    (rankCons rankP2 (rankCons rankP2 (rankCons rankP7 (rankCons rankP37 (rankCons rankP101 (rankCons rankP2521 (rankCons rankP263591 rankNil))))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP251 : Nat.Prime 251 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP13 : Nat.Prime 13 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP23 : Nat.Prime 23 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP199 : Nat.Prime 199 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP476009 : Nat.Prime 476009 := by
  refine byCert _ 3 4 [2, 2, 2, 13, 23, 199]
    (rankCons rankP2 (rankCons rankP2 (rankCons rankP2 (rankCons rankP13 (rankCons rankP23 (rankCons rankP199 rankNil)))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP39863 : Nat.Prime 39863 := by
  have h : ∀ i : Fin 200, 2 ≤ i.val → ¬ i.val ∣ 39863 := by decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro m hm hle
  exact h ⟨m, lt_of_le_of_lt hle (by decide +kernel)⟩ hm

set_option maxRecDepth 10000 in
theorem rankP1993151 : Nat.Prime 1993151 := by
  refine byCert _ 17 5 [2, 5, 5, 39863]
    (rankCons rankP2 (rankCons rankP5 (rankCons rankP5 (rankCons rankP39863 rankNil)))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP96207837407260037 : Nat.Prime 96207837407260037 := by
  refine byCert _ 2 12 [2, 2, 101, 251, 476009, 1993151]
    (rankCons rankP2 (rankCons rankP2 (rankCons rankP101 (rankCons rankP251 (rankCons rankP476009 (rankCons rankP1993151 rankNil)))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP617 : Nat.Prime 617 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP1367 : Nat.Prime 1367 := by
  have h : ∀ i : Fin 37, 2 ≤ i.val → ¬ i.val ∣ 1367 := by decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro m hm hle
  exact h ⟨m, lt_of_le_of_lt hle (by decide +kernel)⟩ hm

set_option maxRecDepth 10000 in
theorem rankP142169 : Nat.Prime 142169 := by
  refine byCert _ 3 4 [2, 2, 2, 13, 1367]
    (rankCons rankP2 (rankCons rankP2 (rankCons rankP2 (rankCons rankP13 (rankCons rankP1367 rankNil))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP11 : Nat.Prime 11 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP17 : Nat.Prime 17 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP29 : Nat.Prime 29 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP162691 : Nat.Prime 162691 := by
  refine byCert _ 7 4 [2, 3, 5, 11, 17, 29]
    (rankCons rankP2 (rankCons rankP3 (rankCons rankP5 (rankCons rankP11 (rankCons rankP17 (rankCons rankP29 rankNil)))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP447877 : Nat.Prime 447877 := by
  refine byCert _ 2 4 [2, 2, 3, 3, 3, 11, 13, 29]
    (rankCons rankP2 (rankCons rankP2 (rankCons rankP3 (rankCons rankP3 (rankCons rankP3 (rankCons rankP11 (rankCons rankP13 (rankCons rankP29 rankNil)))))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP1229 : Nat.Prime 1229 := by
  have h : ∀ i : Fin 36, 2 ≤ i.val → ¬ i.val ∣ 1229 := by decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro m hm hle
  exact h ⟨m, lt_of_le_of_lt hle (by decide +kernel)⟩ hm

set_option maxRecDepth 10000 in
theorem rankP2374429 : Nat.Prime 2374429 := by
  refine byCert _ 2 5 [2, 2, 3, 7, 23, 1229]
    (rankCons rankP2 (rankCons rankP2 (rankCons rankP3 (rankCons rankP7 (rankCons rankP23 (rankCons rankP1229 rankNil)))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP19 : Nat.Prime 19 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP967 : Nat.Prime 967 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP38567 : Nat.Prime 38567 := by
  have h : ∀ i : Fin 197, 2 ≤ i.val → ¬ i.val ∣ 38567 := by decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro m hm hle
  exact h ⟨m, lt_of_le_of_lt hle (by decide +kernel)⟩ hm

set_option maxRecDepth 10000 in
theorem rankP68024783137 : Nat.Prime 68024783137 := by
  refine byCert _ 5 8 [2, 2, 2, 2, 2, 3, 19, 967, 38567]
    (rankCons rankP2 (rankCons rankP2 (rankCons rankP2 (rankCons rankP2 (rankCons rankP2 (rankCons rankP3 (rankCons rankP19 (rankCons rankP967 (rankCons rankP38567 rankNil))))))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP229 : Nat.Prime 229 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP17921 : Nat.Prime 17921 := by
  have h : ∀ i : Fin 134, 2 ≤ i.val → ¬ i.val ∣ 17921 := by decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro m hm hle
  exact h ⟨m, lt_of_le_of_lt hle (by decide +kernel)⟩ hm

set_option maxRecDepth 10000 in
theorem rankP1559 : Nat.Prime 1559 := by
  have h : ∀ i : Fin 40, 2 ≤ i.val → ¬ i.val ∣ 1559 := by decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro m hm hle
  exact h ⟨m, lt_of_le_of_lt hle (by decide +kernel)⟩ hm

set_option maxRecDepth 10000 in
theorem rankP1898863 : Nat.Prime 1898863 := by
  refine byCert _ 3 5 [2, 3, 7, 29, 1559]
    (rankCons rankP2 (rankCons rankP3 (rankCons rankP7 (rankCons rankP29 (rankCons rankP1559 rankNil))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP41774987 : Nat.Prime 41774987 := by
  refine byCert _ 2 6 [2, 11, 1898863]
    (rankCons rankP2 (rankCons rankP11 (rankCons rankP1898863 rankNil))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP12000852158692811 : Nat.Prime 12000852158692811 := by
  refine byCert _ 7 11 [2, 5, 7, 229, 17921, 41774987]
    (rankCons rankP2 (rankCons rankP5 (rankCons rankP7 (rankCons rankP229 (rankCons rankP17921 (rankCons rankP41774987 rankNil)))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP30031942012227933219100853982463211359125974731460998393 : Nat.Prime 30031942012227933219100853982463211359125974731460998393 := by
  refine byCert _ 5 37 [2, 2, 2, 3, 101, 617, 142169, 447877, 162691, 2374429, 68024783137, 12000852158692811]
    (rankCons rankP2 (rankCons rankP2 (rankCons rankP2 (rankCons rankP3 (rankCons rankP101 (rankCons rankP617 (rankCons rankP142169 (rankCons rankP447877 (rankCons rankP162691 (rankCons rankP2374429 (rankCons rankP68024783137 (rankCons rankP12000852158692811 rankNil)))))))))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP1181 : Nat.Prime 1181 := by
  have h : ∀ i : Fin 35, 2 ≤ i.val → ¬ i.val ∣ 1181 := by decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro m hm hle
  exact h ⟨m, lt_of_le_of_lt hle (by decide +kernel)⟩ hm

set_option maxRecDepth 10000 in
theorem rankP3001 : Nat.Prime 3001 := by
  have h : ∀ i : Fin 55, 2 ≤ i.val → ¬ i.val ∣ 3001 := by decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro m hm hle
  exact h ⟨m, lt_of_le_of_lt hle (by decide +kernel)⟩ hm

set_option maxRecDepth 10000 in
theorem rankP8501 : Nat.Prime 8501 := by
  have h : ∀ i : Fin 93, 2 ≤ i.val → ¬ i.val ∣ 8501 := by decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro m hm hle
  exact h ⟨m, lt_of_le_of_lt hle (by decide +kernel)⟩ hm

set_option maxRecDepth 10000 in
theorem rankP73 : Nat.Prime 73 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP394201 : Nat.Prime 394201 := by
  refine byCert _ 7 4 [2, 2, 2, 3, 3, 3, 5, 5, 73]
    (rankCons rankP2 (rankCons rankP2 (rankCons rankP2 (rankCons rankP3 (rankCons rankP3 (rankCons rankP3 (rankCons rankP5 (rankCons rankP5 (rankCons rankP73 rankNil))))))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP139 : Nat.Prime 139 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP2347 : Nat.Prime 2347 := by
  have h : ∀ i : Fin 49, 2 ≤ i.val → ¬ i.val ∣ 2347 := by decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro m hm hle
  exact h ⟨m, lt_of_le_of_lt hle (by decide +kernel)⟩ hm

set_option maxRecDepth 10000 in
theorem rankP61070817601 : Nat.Prime 61070817601 := by
  refine byCert _ 11 8 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 13, 139, 2347]
    (rankCons rankP2 (rankCons rankP2 (rankCons rankP2 (rankCons rankP2 (rankCons rankP2 (rankCons rankP2 (rankCons rankP3 (rankCons rankP3 (rankCons rankP5 (rankCons rankP5 (rankCons rankP13 (rankCons rankP139 (rankCons rankP2347 rankNil))))))))))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP11593 : Nat.Prime 11593 := by
  have h : ∀ i : Fin 108, 2 ≤ i.val → ¬ i.val ∣ 11593 := by decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro m hm hle
  exact h ⟨m, lt_of_le_of_lt hle (by decide +kernel)⟩ hm

set_option maxRecDepth 10000 in
theorem rankP25889 : Nat.Prime 25889 := by
  have h : ∀ i : Fin 161, 2 ≤ i.val → ¬ i.val ∣ 25889 := by decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro m hm hle
  exact h ⟨m, lt_of_le_of_lt hle (by decide +kernel)⟩ hm

set_option maxRecDepth 10000 in
theorem rankP124254307278001 : Nat.Prime 124254307278001 := by
  refine byCert _ 7 10 [2, 2, 2, 2, 3, 3, 5, 5, 5, 23, 11593, 25889]
    (rankCons rankP2 (rankCons rankP2 (rankCons rankP2 (rankCons rankP2 (rankCons rankP3 (rankCons rankP3 (rankCons rankP5 (rankCons rankP5 (rankCons rankP5 (rankCons rankP23 (rankCons rankP11593 (rankCons rankP25889 rankNil)))))))))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP109 : Nat.Prime 109 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP673 : Nat.Prime 673 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP97 : Nat.Prime 97 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP283 : Nat.Prime 283 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP487 : Nat.Prime 487 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP213898193 : Nat.Prime 213898193 := by
  refine byCert _ 3 6 [2, 2, 2, 2, 97, 283, 487]
    (rankCons rankP2 (rankCons rankP2 (rankCons rankP2 (rankCons rankP2 (rankCons rankP97 (rankCons rankP283 (rankCons rankP487 rankNil))))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP427796387 : Nat.Prime 427796387 := by
  refine byCert _ 2 6 [2, 213898193]
    (rankCons rankP2 (rankCons rankP213898193 rankNil)) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP10267113289 : Nat.Prime 10267113289 := by
  refine byCert _ 7 7 [2, 2, 2, 3, 427796387]
    (rankCons rankP2 (rankCons rankP2 (rankCons rankP2 (rankCons rankP3 (rankCons rankP427796387 rankNil))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP233 : Nat.Prime 233 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP1993 : Nat.Prime 1993 := by
  have h : ∀ i : Fin 45, 2 ≤ i.val → ¬ i.val ∣ 1993 := by decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro m hm hle
  exact h ⟨m, lt_of_le_of_lt hle (by decide +kernel)⟩ hm

set_option maxRecDepth 10000 in
theorem rankP16294708211 : Nat.Prime 16294708211 := by
  refine byCert _ 2 7 [2, 5, 11, 11, 29, 233, 1993]
    (rankCons rankP2 (rankCons rankP5 (rankCons rankP11 (rankCons rankP11 (rankCons rankP29 (rankCons rankP233 (rankCons rankP1993 rankNil))))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP1576296974541931631554139 : Nat.Prime 1576296974541931631554139 := by
  refine byCert _ 2 17 [2, 7, 673, 10267113289, 16294708211]
    (rankCons rankP2 (rankCons rankP7 (rankCons rankP673 (rankCons rankP10267113289 (rankCons rankP16294708211 rankNil))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP421 : Nat.Prime 421 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP378901 : Nat.Prime 378901 := by
  refine byCert _ 2 4 [2, 2, 3, 3, 5, 5, 421]
    (rankCons rankP2 (rankCons rankP2 (rankCons rankP3 (rankCons rankP3 (rankCons rankP5 (rankCons rankP5 (rankCons rankP421 rankNil))))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP191 : Nat.Prime 191 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP553901 : Nat.Prime 553901 := by
  refine byCert _ 2 4 [2, 2, 5, 5, 29, 191]
    (rankCons rankP2 (rankCons rankP2 (rankCons rankP5 (rankCons rankP5 (rankCons rankP29 (rankCons rankP191 rankNil)))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP1107803 : Nat.Prime 1107803 := by
  refine byCert _ 2 5 [2, 553901]
    (rankCons rankP2 (rankCons rankP553901 rankNil)) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP2087 : Nat.Prime 2087 := by
  have h : ∀ i : Fin 46, 2 ≤ i.val → ¬ i.val ∣ 2087 := by decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro m hm hle
  exact h ⟨m, lt_of_le_of_lt hle (by decide +kernel)⟩ hm

set_option maxRecDepth 10000 in
theorem rankP13999597 : Nat.Prime 13999597 := by
  refine byCert _ 5 5 [2, 2, 3, 13, 43, 2087]
    (rankCons rankP2 (rankCons rankP2 (rankCons rankP3 (rankCons rankP13 (rankCons rankP43 (rankCons rankP2087 rankNil)))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP55998389 : Nat.Prime 55998389 := by
  refine byCert _ 2 6 [2, 2, 13999597]
    (rankCons rankP2 (rankCons rankP2 (rankCons rankP13999597 rankNil))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP29683 : Nat.Prime 29683 := by
  have h : ∀ i : Fin 173, 2 ≤ i.val → ¬ i.val ∣ 29683 := by decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  intro m hm hle
  exact h ⟨m, lt_of_le_of_lt hle (by decide +kernel)⟩ hm

set_option maxRecDepth 10000 in
theorem rankP356197 : Nat.Prime 356197 := by
  refine byCert _ 2 4 [2, 2, 3, 29683]
    (rankCons rankP2 (rankCons rankP2 (rankCons rankP3 (rankCons rankP29683 rankNil)))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP1424789 : Nat.Prime 1424789 := by
  refine byCert _ 2 5 [2, 2, 356197]
    (rankCons rankP2 (rankCons rankP2 (rankCons rankP356197 rankNil))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP31 : Nat.Prime 31 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP443 : Nat.Prime 443 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP653 : Nat.Prime 653 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP1022311987 : Nat.Prime 1022311987 := by
  refine byCert _ 2 6 [2, 3, 19, 31, 443, 653]
    (rankCons rankP2 (rankCons rankP3 (rankCons rankP19 (rankCons rankP31 (rankCons rankP443 (rankCons rankP653 rankNil)))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP553499971985382341 : Nat.Prime 553499971985382341 := by
  refine byCert _ 2 12 [2, 2, 5, 19, 1424789, 1022311987]
    (rankCons rankP2 (rankCons rankP2 (rankCons rankP5 (rankCons rankP19 (rankCons rankP1424789 (rankCons rankP1022311987 rankNil)))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP4553543283198228885176450887097892256451 : Nat.Prime 4553543283198228885176450887097892256451 := by
  refine byCert _ 2 27 [2, 5, 5, 7, 378901, 1107803, 55998389, 553499971985382341]
    (rankCons rankP2 (rankCons rankP5 (rankCons rankP5 (rankCons rankP7 (rankCons rankP378901 (rankCons rankP1107803 (rankCons rankP55998389 (rankCons rankP553499971985382341 rankNil)))))))) ?_
  decide +kernel

set_option maxRecDepth 10000 in
theorem rankP16758435627223658802353128980509765910556138571016687543698189838663420001 : Nat.Prime 16758435627223658802353128980509765910556138571016687543698189838663420001 := by
  refine byCert _ 11 49 [2, 2, 2, 2, 2, 3, 3, 5, 5, 5, 5, 7, 17, 109, 1576296974541931631554139, 4553543283198228885176450887097892256451]
    (rankCons rankP2 (rankCons rankP2 (rankCons rankP2 (rankCons rankP2 (rankCons rankP2 (rankCons rankP3 (rankCons rankP3 (rankCons rankP5 (rankCons rankP5 (rankCons rankP5 (rankCons rankP5 (rankCons rankP7 (rankCons rankP17 (rankCons rankP109 (rankCons rankP1576296974541931631554139 (rankCons rankP4553543283198228885176450887097892256451 rankNil)))))))))))))))) ?_
  decide +kernel

set_option maxRecDepth 30000 in
theorem rank_not101 {p : ℕ} (hp : p.Prime) (p5 : p ≠ 5)
    (hdiv : p^2 ∣ 9^101+1) : False := by
  exact rankExclude 101 p [2, 5, 1189912513, 69531972955397, 96207837407260037, 30031942012227933219100853982463211359125974731460998393]
    (rankCons rankP2 (rankCons rankP5 (rankCons rankP1189912513 (rankCons rankP69531972955397 (rankCons rankP96207837407260037 (rankCons rankP30031942012227933219100853982463211359125974731460998393 rankNil)))))) (by decide +kernel) (by decide +kernel) hp p5 hdiv

set_option maxRecDepth 30000 in
theorem rank_not125 {p : ℕ} (hp : p.Prime) (p5 : p ≠ 5)
    (hdiv : p^2 ∣ 9^125+1) : False := by
  exact rankExclude 125 p [2, 5, 5, 5, 5, 101, 1181, 3001, 8501, 394201, 61070817601, 124254307278001, 16758435627223658802353128980509765910556138571016687543698189838663420001]
    (rankCons rankP2 (rankCons rankP5 (rankCons rankP5 (rankCons rankP5 (rankCons rankP5 (rankCons rankP101 (rankCons rankP1181 (rankCons rankP3001 (rankCons rankP8501 (rankCons rankP394201 (rankCons rankP61070817601 (rankCons rankP124254307278001 (rankCons rankP16758435627223658802353128980509765910556138571016687543698189838663420001 rankNil))))))))))))) (by decide +kernel) (by decide +kernel) hp p5 hdiv

theorem rank_not25 {p : ℕ} (hp : p.Prime) (ne : p ≠ 5)
    (hd : p^2 ∣ 9^25+1) : False := by
  exact rankExclude 25 p [2, 5, 5, 5, 101, 1181, 394201, 61070817601]
    (rankCons rankP2 (rankCons rankP5 (rankCons rankP5 (rankCons rankP5 (rankCons rankP101 (rankCons rankP1181 (rankCons rankP394201 (rankCons rankP61070817601 rankNil)))))))) (by decide +kernel) (by decide +kernel) hp ne hd

/-!
For d from 505 through 25000000 it suffices to check the orders whose
prime factors lie in the table. The product M uses all terms 4dt+1 up
to 100000000. The square of any candidate prime divides M². Each of
the following six certificates bounds gcd(M²,9^d+1) by divisibility
into the same integer. Its factors above 62500 occur only once.
-/

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem rangeGCD0 : ∀ d ∈ ([505] : List ℕ),
      let m := (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
        (fun a n => if n = 0 then 1 else 4*d*a+1)
        (fun _ g a n => if n ≤ 1 then (if n = 0 then 1 else 4*d*a+1) else
          g a (n/2) * g (a+n/2) (n-n/2)) 16 1 (24999999 / d))^2
      Nat.gcd m (if d ≤ 15005 then 9^d+1 else
        (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
          (fun _ g a => ((g (a/32))^32 * 9^(a%32)) % m) 5 d)+1) ∣
        722447149096785697632907809992979530919063472274289578820317125199676869692164907991936255817288598113041449561145246180775848370020519279213115430529350927076898126806989647673630902845 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem rangeGCD1 : ∀ d ∈ ([625] : List ℕ),
      let m := (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
        (fun a n => if n = 0 then 1 else 4*d*a+1)
        (fun _ g a n => if n ≤ 1 then (if n = 0 then 1 else 4*d*a+1) else
          g a (n/2) * g (a+n/2) (n-n/2)) 16 1 (24999999 / d))^2
      Nat.gcd m (if d ≤ 15005 then 9^d+1 else
        (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
          (fun _ g a => ((g (a/32))^32 * 9^(a%32)) % m) 5 d)+1) ∣
        722447149096785697632907809992979530919063472274289578820317125199676869692164907991936255817288598113041449561145246180775848370020519279213115430529350927076898126806989647673630902845 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem rangeGCD2 : ∀ d ∈ ([1181] : List ℕ),
      let m := (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
        (fun a n => if n = 0 then 1 else 4*d*a+1)
        (fun _ g a n => if n ≤ 1 then (if n = 0 then 1 else 4*d*a+1) else
          g a (n/2) * g (a+n/2) (n-n/2)) 16 1 (24999999 / d))^2
      Nat.gcd m (if d ≤ 15005 then 9^d+1 else
        (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
          (fun _ g a => ((g (a/32))^32 * 9^(a%32)) % m) 5 d)+1) ∣
        722447149096785697632907809992979530919063472274289578820317125199676869692164907991936255817288598113041449561145246180775848370020519279213115430529350927076898126806989647673630902845 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem rangeGCD3 : ∀ d ∈ ([2525, 3001, 3125] : List ℕ),
      let m := (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
        (fun a n => if n = 0 then 1 else 4*d*a+1)
        (fun _ g a n => if n ≤ 1 then (if n = 0 then 1 else 4*d*a+1) else
          g a (n/2) * g (a+n/2) (n-n/2)) 16 1 (24999999 / d))^2
      Nat.gcd m (if d ≤ 15005 then 9^d+1 else
        (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
          (fun _ g a => ((g (a/32))^32 * 9^(a%32)) % m) 5 d)+1) ∣
        722447149096785697632907809992979530919063472274289578820317125199676869692164907991936255817288598113041449561145246180775848370020519279213115430529350927076898126806989647673630902845 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem rangeGCD4 : ∀ d ∈ ([5905, 8501, 10201, 12625, 15005] : List ℕ),
      let m := (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
        (fun a n => if n = 0 then 1 else 4*d*a+1)
        (fun _ g a n => if n ≤ 1 then (if n = 0 then 1 else 4*d*a+1) else
          g a (n/2) * g (a+n/2) (n-n/2)) 16 1 (24999999 / d))^2
      Nat.gcd m (if d ≤ 15005 then 9^d+1 else
        (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
          (fun _ g a => ((g (a/32))^32 * 9^(a%32)) % m) 5 d)+1) ∣
        722447149096785697632907809992979530919063472274289578820317125199676869692164907991936255817288598113041449561145246180775848370020519279213115430529350927076898126806989647673630902845 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem rangeGCD5 : ∀ d ∈ ([15625, 29525, 42505, 51005, 62501, 63125, 75025, 78125, 119281, 147625, 170021, 212501, 212525, 255025, 303101, 312505, 315625, 375125, 390625, 394201, 596405, 738125, 850105, 858601, 1020101, 1030301, 1062505, 1062625, 1151401, 1224121, 1250021, 1275125, 1394761, 1515505, 1562525, 1578125, 1875625, 1953125, 1971005, 2007701, 2982025, 3544181, 3690625, 4250021, 4250525, 4293005, 5100505, 5151505, 5312525, 5313125, 5757005, 6120605, 6250105, 6312601, 6375625, 6973805, 7577525, 7812625, 7890625, 9006001, 9375001, 9378125, 9765625, 9855025, 10038505, 10039681, 10937501, 12047381, 14910125, 17172121, 17256773, 17720905, 18453125, 20402021, 20402521, 21250105, 21252625, 21462601, 21465025] : List ℕ),
      let m := (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
        (fun a n => if n = 0 then 1 else 4*d*a+1)
        (fun _ g a n => if n ≤ 1 then (if n = 0 then 1 else 4*d*a+1) else
          g a (n/2) * g (a+n/2) (n-n/2)) 16 1 (24999999 / d))^2
      Nat.gcd m (if d ≤ 15005 then 9^d+1 else
        (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
          (fun _ g a => ((g (a/32))^32 * 9^(a%32)) % m) 5 d)+1) ∣
        722447149096785697632907809992979530919063472274289578820317125199676869692164907991936255817288598113041449561145246180775848370020519279213115430529350927076898126806989647673630902845 := by
  decide +kernel

-- Divide and conquer product of the terms 4*d*t+1 with a ≤ t < a+n.
theorem progress_factor (d t f a n : ℕ) (en : n ≤ 2^f)
    (lo : a ≤ t) (hi : t < a+n) : 4*d*t+1 ∣ (fun d : ℕ =>
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
          (fun a n => if n = 0 then 1 else 4*d*a+1)
          (fun _ g a n => if n ≤ 1 then (if n = 0 then 1 else 4*d*a+1) else
            g a (n/2) * g (a+n/2) (n-n/2))) d f a n := by
  induction f generalizing a n with
  | zero =>
    rw [pow_zero] at en
    rw [show n=1 by omega,show a=t by omega]
    exact dvd_refl _
  | succ f ih =>
    have eq : (fun d : ℕ =>
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
          (fun a n => if n = 0 then 1 else 4*d*a+1)
          (fun _ g a n => if n ≤ 1 then (if n = 0 then 1 else 4*d*a+1) else
            g a (n/2) * g (a+n/2) (n-n/2))) d (f+1) a n =
        (if n ≤ 1 then (if n = 0 then 1 else 4*d*a+1) else
          (fun d : ℕ =>
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
          (fun a n => if n = 0 then 1 else 4*d*a+1)
          (fun _ g a n => if n ≤ 1 then (if n = 0 then 1 else 4*d*a+1) else
            g a (n/2) * g (a+n/2) (n-n/2))) d f a (n/2)*(fun d : ℕ =>
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
          (fun a n => if n = 0 then 1 else 4*d*a+1)
          (fun _ g a n => if n ≤ 1 then (if n = 0 then 1 else 4*d*a+1) else
            g a (n/2) * g (a+n/2) (n-n/2))) d f (a+n/2) (n-n/2)) := rfl
    rw [eq]
    rw [pow_succ] at en
    split
    · rw [if_neg (by omega), show a=t by omega]
    · by_cases ht : t < a+n/2
      · exact dvd_mul_of_dvd_left (ih a (n/2) (by omega) lo ht) _
      · exact dvd_mul_of_dvd_right (ih (a+n/2) (n-n/2) (by omega) (by omega) (by omega)) _

theorem progress_large {q d : ℕ} (hq : 62500 < q) (b : q ≤ 100000000)
    (h4 : 4*d ∣ q-1) (hd : 505 ≤ d) :
    q ∣ (fun d : ℕ =>
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
          (fun a n => if n = 0 then 1 else 4*d*a+1)
          (fun _ g a n => if n ≤ 1 then (if n = 0 then 1 else 4*d*a+1) else
            g a (n/2) * g (a+n/2) (n-n/2))) d 16 1 (24999999 / d) := by
  obtain ⟨t,ht⟩ := h4
  have eq : q=4*d*t+1 := by omega
  have lo : 1 ≤ t := by by_contra! hn; rw [show t=0 by omega,mul_zero] at ht; omega
  have hi : t ≤ 24999999 / d := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
    rw [mul_comm]
    rw [mul_assoc] at ht
    omega
  have en : 24999999 / d ≤ 2^16 := by
    have le := Nat.div_le_div_left hd (by decide : 0 < 505) (a:=24999999)
    omega
  exact eq.symm ▸ (progress_factor d t 16 1 (24999999/d) en lo (by omega))

theorem pow32 (m f n : ℕ) (h : n < 32^f) :
    (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ g a => ((g (a/32))^32 * 9^(a%32)) % m) f) n ≡ 9^n [MOD m] := by
  induction f generalizing n with
  | zero =>
    rw [pow_zero] at h
    rw [show n = 0 by omega, pow_zero]
    exact Nat.ModEq.rfl
  | succ f ih =>
    rw [pow_succ] at h
    have hz := ((ih (n/32) (by omega)).pow 32).mul_right (9^(n%32))
    rw [← pow_mul, ← pow_add, show n/32*32+n%32=n by omega] at hz
    exact (Nat.mod_modEq _ _).trans hz

theorem all_products :
    (([1, 5, 25, 101, 125, 505, 625, 1181, 2525, 3001, 3125, 5905, 8501, 10201, 12625, 15005,
          15625, 29525, 42505, 51005, 62501, 63125, 75025, 78125, 119281, 147625, 170021, 212501,
          212525, 255025, 303101, 312505, 315625, 375125, 390625, 394201, 596405, 738125, 850105,
          858601, 1020101, 1030301, 1062505, 1062625, 1151401, 1224121, 1250021, 1275125, 1394761,
          1515505, 1562525, 1578125, 1875625, 1953125, 1971005, 2007701, 2982025, 3544181,
          3690625, 4250021, 4250525, 4293005, 5100505, 5151505, 5312525, 5313125, 5757005,
          6120605, 6250105, 6312601, 6375625, 6973805, 7577525, 7812625, 7890625, 9006001,
          9375001, 9378125, 9765625, 9855025, 10038505, 10039681, 10937501, 12047381, 14910125,
          17172121, 17256773, 17720905, 18453125, 20402021, 20402521, 21250105, 21252625,
          21462601, 21465025] : List ℕ).all fun d => ([5, 101, 1181, 3001, 8501, 62501, 170021, 212501, 394201, 1020101, 1151401, 1224121,
          1250021, 2007701, 4250021, 9375001, 10937501, 17256773, 20402021, 20402521] : List ℕ).all fun q =>
      decide (25000000 < q*d) || ([1, 5, 25, 101, 125, 505, 625, 1181, 2525, 3001, 3125, 5905, 8501, 10201, 12625, 15005,
          15625, 29525, 42505, 51005, 62501, 63125, 75025, 78125, 119281, 147625, 170021, 212501,
          212525, 255025, 303101, 312505, 315625, 375125, 390625, 394201, 596405, 738125, 850105,
          858601, 1020101, 1030301, 1062505, 1062625, 1151401, 1224121, 1250021, 1275125, 1394761,
          1515505, 1562525, 1578125, 1875625, 1953125, 1971005, 2007701, 2982025, 3544181,
          3690625, 4250021, 4250525, 4293005, 5100505, 5151505, 5312525, 5313125, 5757005,
          6120605, 6250105, 6312601, 6375625, 6973805, 7577525, 7812625, 7890625, 9006001,
          9375001, 9378125, 9765625, 9855025, 10038505, 10039681, 10937501, 12047381, 14910125,
          17172121, 17256773, 17720905, 18453125, 20402021, 20402521, 21250105, 21252625,
          21462601, 21465025] : List ℕ).contains (q*d)) = true := by
  decide +kernel

theorem in_ranks {d : ℕ} (ne : d ≠ 0) (b : d ≤ 25000000)
    (h : ∀ q : ℕ, q.Prime → q ∣ d → q ∈ ([5, 101, 1181, 3001, 8501, 62501, 170021, 212501, 394201, 1020101, 1151401, 1224121,
          1250021, 2007701, 4250021, 9375001, 10937501, 17256773, 20402021, 20402521] : List ℕ)) : d ∈ ([1, 5, 25, 101, 125, 505, 625, 1181, 2525, 3001, 3125, 5905, 8501, 10201, 12625, 15005,
          15625, 29525, 42505, 51005, 62501, 63125, 75025, 78125, 119281, 147625, 170021, 212501,
          212525, 255025, 303101, 312505, 315625, 375125, 390625, 394201, 596405, 738125, 850105,
          858601, 1020101, 1030301, 1062505, 1062625, 1151401, 1224121, 1250021, 1275125, 1394761,
          1515505, 1562525, 1578125, 1875625, 1953125, 1971005, 2007701, 2982025, 3544181,
          3690625, 4250021, 4250525, 4293005, 5100505, 5151505, 5312525, 5313125, 5757005,
          6120605, 6250105, 6312601, 6375625, 6973805, 7577525, 7812625, 7890625, 9006001,
          9375001, 9378125, 9765625, 9855025, 10038505, 10039681, 10937501, 12047381, 14910125,
          17172121, 17256773, 17720905, 18453125, 20402021, 20402521, 21250105, 21252625,
          21462601, 21465025] : List ℕ) := by
  induction d using induction_on_primes with
  | zero => contradiction
  | one => decide
  | prime_mul q n hp ih =>
    have nn : n ≠ 0 := fun hz => ne (by rw [hz, mul_zero])
    have ln := Nat.le_of_dvd (Nat.pos_of_ne_zero ne) (Nat.dvd_mul_left n q)
    have hn := ih nn (by omega) (fun t ht hd => h t ht (hd.trans (Nat.dvd_mul_left n q)))
    have row := List.all_eq_true.mp all_products n hn
    have x := List.all_eq_true.mp row q (h q hp (Nat.dvd_mul_right q n))
    simpa [not_lt.mpr b] using x

-- Every large prime in this pool must equal one of the listed factors.
-- A proper cofactor would have size at most 1600.
set_option maxRecDepth 20000 in
theorem pool_values :
    ∀ y ∈ ([5, 101, 1181, 3001, 8501, 62501, 170021, 212501, 1020101, 1151401, 1224121, 1250021,
          2007701, 4250021, 9375001, 10937501, 17256773, 20402021, 20402521, 28125001, 29750141,
          31562501, 36372121, 38722997, 42434141, 43514501, 62102881, 66948529, 75925301,
          85860101] : List ℕ), 0 < y ∧ y ≤ 100000000 ∧
      (62500 < y → y.gcd (Nat.factorial 1600) = 1) ∧
      (y ≤ 25000000 → y ∈ ([5, 101, 1181, 3001, 8501, 62501, 170021, 212501, 394201, 1020101, 1151401, 1224121,
          1250021, 2007701, 4250021, 9375001, 10937501, 17256773, 20402021, 20402521] : List ℕ)) ∧ ¬ y^2 ∣ 722447149096785697632907809992979530919063472274289578820317125199676869692164907991936255817288598113041449561145246180775848370020519279213115430529350927076898126806989647673630902845 := by
  decide +kernel

theorem pool_factors {q : ℕ} (hq : q.Prime) (big : 62500 < q)
    (div : q ∣ 722447149096785697632907809992979530919063472274289578820317125199676869692164907991936255817288598113041449561145246180775848370020519279213115430529350927076898126806989647673630902845) :
    (q ≤ 25000000 → q ∈ ([5, 101, 1181, 3001, 8501, 62501, 170021, 212501, 394201, 1020101, 1151401, 1224121,
          1250021, 2007701, 4250021, 9375001, 10937501, 17256773, 20402021, 20402521] : List ℕ)) ∧ ¬q^2 ∣ 722447149096785697632907809992979530919063472274289578820317125199676869692164907991936255817288598113041449561145246180775848370020519279213115430529350927076898126806989647673630902845 := by
  have pick (L : List ℕ) (h : q ∣ L.prod) : ∃ y ∈ L, q ∣ y := by
    induction L with
    | nil => rw [List.prod_nil] at h; exact (hq.not_dvd_one h).elim
    | cons a L ih =>
      rw [List.prod_cons] at h
      rcases hq.dvd_mul.mp h with d|d
      · exact ⟨a,List.mem_cons_self,d⟩
      · obtain ⟨y,hy,dy⟩ := ih d
        exact ⟨y,List.mem_cons_of_mem _ hy,dy⟩
  rw [show 722447149096785697632907809992979530919063472274289578820317125199676869692164907991936255817288598113041449561145246180775848370020519279213115430529350927076898126806989647673630902845=([5, 101, 1181, 3001, 8501, 62501, 170021, 212501, 1020101, 1151401, 1224121, 1250021,
          2007701, 4250021, 9375001, 10937501, 17256773, 20402021, 20402521, 28125001, 29750141,
          31562501, 36372121, 38722997, 42434141, 43514501, 62102881, 66948529, 75925301,
          85860101] : List ℕ).prod by decide +kernel] at div
  obtain ⟨y,hy,dy⟩ := pick ([5, 101, 1181, 3001, 8501, 62501, 170021, 212501, 1020101, 1151401, 1224121, 1250021,
          2007701, 4250021, 9375001, 10937501, 17256773, 20402021, 20402521, 28125001, 29750141,
          31562501, 36372121, 38722997, 42434141, 43514501, 62102881, 66948529, 75925301,
          85860101] : List ℕ) div
  obtain ⟨pos,ub,hg,lo,no⟩ := pool_values y hy
  have eq : q=y := by
    have gg := hg (lt_of_lt_of_le big (Nat.le_of_dvd pos dy))
    obtain ⟨j,hj⟩ := dy
    have jy : j ∣ y := by rw [hj]; exact Nat.dvd_mul_left _ _
    have jp : 0 < j := by by_contra! hjj; rw [show j=0 by omega,mul_zero] at hj; omega
    have js : j ≤ 1600 := by
      have := Nat.mul_le_mul_right j big
      omega
    have dj := Nat.dvd_gcd jy (Nat.dvd_factorial jp js)
    rw [gg] at dj
    rw [Nat.eq_one_of_dvd_one dj,mul_one] at hj
    exact hj.symm
  rw [eq]
  exact ⟨lo,no⟩

theorem pool_test {d : ℕ} (mem : d ∈ ([1, 5, 25, 101, 125, 505, 625, 1181, 2525, 3001, 3125, 5905, 8501, 10201, 12625, 15005,
          15625, 29525, 42505, 51005, 62501, 63125, 75025, 78125, 119281, 147625, 170021, 212501,
          212525, 255025, 303101, 312505, 315625, 375125, 390625, 394201, 596405, 738125, 850105,
          858601, 1020101, 1030301, 1062505, 1062625, 1151401, 1224121, 1250021, 1275125, 1394761,
          1515505, 1562525, 1578125, 1875625, 1953125, 1971005, 2007701, 2982025, 3544181,
          3690625, 4250021, 4250525, 4293005, 5100505, 5151505, 5312525, 5313125, 5757005,
          6120605, 6250105, 6312601, 6375625, 6973805, 7577525, 7812625, 7890625, 9006001,
          9375001, 9378125, 9765625, 9855025, 10038505, 10039681, 10937501, 12047381, 14910125,
          17172121, 17256773, 17720905, 18453125, 20402021, 20402521, 21250105, 21252625,
          21462601, 21465025] : List ℕ)) (hd : 505 ≤ d) :
      let m := (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
        (fun a n => if n = 0 then 1 else 4*d*a+1)
        (fun _ g a n => if n ≤ 1 then (if n = 0 then 1 else 4*d*a+1) else
          g a (n/2) * g (a+n/2) (n-n/2)) 16 1 (24999999 / d))^2
      Nat.gcd m (if d ≤ 15005 then 9^d+1 else
        (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
          (fun _ g a => ((g (a/32))^32 * 9^(a%32)) % m) 5 d)+1) ∣
        722447149096785697632907809992979530919063472274289578820317125199676869692164907991936255817288598113041449561145246180775848370020519279213115430529350927076898126806989647673630902845 := by
  have ee : ([1, 5, 25, 101, 125, 505, 625, 1181, 2525, 3001, 3125, 5905, 8501, 10201, 12625, 15005,
          15625, 29525, 42505, 51005, 62501, 63125, 75025, 78125, 119281, 147625, 170021, 212501,
          212525, 255025, 303101, 312505, 315625, 375125, 390625, 394201, 596405, 738125, 850105,
          858601, 1020101, 1030301, 1062505, 1062625, 1151401, 1224121, 1250021, 1275125, 1394761,
          1515505, 1562525, 1578125, 1875625, 1953125, 1971005, 2007701, 2982025, 3544181,
          3690625, 4250021, 4250525, 4293005, 5100505, 5151505, 5312525, 5313125, 5757005,
          6120605, 6250105, 6312601, 6375625, 6973805, 7577525, 7812625, 7890625, 9006001,
          9375001, 9378125, 9765625, 9855025, 10038505, 10039681, 10937501, 12047381, 14910125,
          17172121, 17256773, 17720905, 18453125, 20402021, 20402521, 21250105, 21252625,
          21462601, 21465025] : List ℕ) = 1 :: 5 :: 25 :: 101 :: 125 :: ([505] ++ [625] ++ [1181] ++ [2525, 3001, 3125] ++ [5905, 8501, 10201, 12625, 15005] ++ [15625, 29525, 42505, 51005, 62501, 63125, 75025, 78125, 119281, 147625, 170021, 212501, 212525, 255025, 303101, 312505, 315625, 375125, 390625, 394201, 596405, 738125, 850105, 858601, 1020101, 1030301, 1062505, 1062625, 1151401, 1224121, 1250021, 1275125, 1394761, 1515505, 1562525, 1578125, 1875625, 1953125, 1971005, 2007701, 2982025, 3544181, 3690625, 4250021, 4250525, 4293005, 5100505, 5151505, 5312525, 5313125, 5757005, 6120605, 6250105, 6312601, 6375625, 6973805, 7577525, 7812625, 7890625, 9006001, 9375001, 9378125, 9765625, 9855025, 10038505, 10039681, 10937501, 12047381, 14910125, 17172121, 17256773, 17720905, 18453125, 20402021, 20402521, 21250105, 21252625, 21462601, 21465025]) := by rfl
  rw [ee,List.mem_cons,List.mem_cons,List.mem_cons,List.mem_cons,List.mem_cons] at mem
  rcases mem with h|h|h|h|h|h
  · omega
  · omega
  · omega
  · omega
  · omega
  simp only [List.mem_append] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact rangeGCD0 d h
  · exact rangeGCD1 d h
  · exact rangeGCD2 d h
  · exact rangeGCD3 d h
  · exact rangeGCD4 d h
  · exact rangeGCD5 d h

theorem in_pool {d q n : ℕ} (mem : d ∈ ([1, 5, 25, 101, 125, 505, 625, 1181, 2525, 3001, 3125, 5905, 8501, 10201, 12625, 15005,
          15625, 29525, 42505, 51005, 62501, 63125, 75025, 78125, 119281, 147625, 170021, 212501,
          212525, 255025, 303101, 312505, 315625, 375125, 390625, 394201, 596405, 738125, 850105,
          858601, 1020101, 1030301, 1062505, 1062625, 1151401, 1224121, 1250021, 1275125, 1394761,
          1515505, 1562525, 1578125, 1875625, 1953125, 1971005, 2007701, 2982025, 3544181,
          3690625, 4250021, 4250525, 4293005, 5100505, 5151505, 5312525, 5313125, 5757005,
          6120605, 6250105, 6312601, 6375625, 6973805, 7577525, 7812625, 7890625, 9006001,
          9375001, 9378125, 9765625, 9855025, 10038505, 10039681, 10937501, 12047381, 14910125,
          17172121, 17256773, 17720905, 18453125, 20402021, 20402521, 21250105, 21252625,
          21462601, 21465025] : List ℕ))
    (hd : 505 ≤ d) (bd : d ≤ 25000000) (hq : 62500 < q) (b : q ≤ 100000000)
    (h4 : 4*d ∣ q-1) (hn : n ≤ 2) (hv : q^n ∣ 9^d+1) :
    q^n ∣ 722447149096785697632907809992979530919063472274289578820317125199676869692164907991936255817288598113041449561145246180775848370020519279213115430529350927076898126806989647673630902845 := by
  let m := ((fun d : ℕ =>
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
          (fun a n => if n = 0 then 1 else 4*d*a+1)
          (fun _ g a n => if n ≤ 1 then (if n = 0 then 1 else 4*d*a+1) else
            g a (n/2) * g (a+n/2) (n-n/2))) d 16 1 (24999999 / d))^2
  have dm : q^n ∣ m := pow_dvd_pow_of_dvd_of_le (progress_large hq b h4 hd) hn
  apply Dvd.dvd.trans _ (pool_test mem hd)
  apply Nat.dvd_gcd dm
  split
  · exact hv
  · exact ((pow32 m 5 d (by omega)).add_right 1 |>.dvd_iff dm).mpr hv

/-! The induction on primes and the two uniform bounds -/

theorem short_members {q : ℕ} (hq : q.Prime) (lo : 62500 < q) (b : q ≤ 25000000)
    (h : q ∣ 9^25+1 ∨ q ∣ 9^101+1 ∨ q ∣ 9^125+1) :
    q ∈ ([5, 101, 1181, 3001, 8501, 62501, 170021, 212501, 394201, 1020101, 1151401, 1224121,
          1250021, 2007701, 4250021, 9375001, 10937501, 17256773, 20402021, 20402521] : List ℕ) := by
  have aux (L : List ℕ) (hL : ∀ t ∈ L, Nat.Prime t)
      (hl : ∀ t ∈ L, 62500 < t → t ≤ 25000000 → t ∈ ([5, 101, 1181, 3001, 8501, 62501, 170021, 212501, 394201, 1020101, 1151401, 1224121,
          1250021, 2007701, 4250021, 9375001, 10937501, 17256773, 20402021, 20402521] : List ℕ))
      (hd : q ∣ L.prod) : q ∈ ([5, 101, 1181, 3001, 8501, 62501, 170021, 212501, 394201, 1020101, 1151401, 1224121,
          1250021, 2007701, 4250021, 9375001, 10937501, 17256773, 20402021, 20402521] : List ℕ) :=
    hl q (mem_list_primes_of_dvd_prod hq.prime (fun t ht => (hL t ht).prime) hd) lo b
  rcases h with h|h|h
  · apply aux [2, 5, 5, 5, 101, 1181, 394201, 61070817601]
      (rankCons rankP2 (rankCons rankP5 (rankCons rankP5 (rankCons rankP5 (rankCons rankP101 (rankCons rankP1181 (rankCons rankP394201 (rankCons rankP61070817601 rankNil))))))))
      (by decide +kernel)
    rwa [show ([2, 5, 5, 5, 101, 1181, 394201, 61070817601] : List ℕ).prod = 9^25+1 by decide +kernel]
  · apply aux [2, 5, 1189912513, 69531972955397, 96207837407260037, 30031942012227933219100853982463211359125974731460998393]
      (rankCons rankP2 (rankCons rankP5 (rankCons rankP1189912513 (rankCons rankP69531972955397 (rankCons rankP96207837407260037 (rankCons rankP30031942012227933219100853982463211359125974731460998393 rankNil))))))
      (by decide +kernel)
    rwa [show ([2, 5, 1189912513, 69531972955397, 96207837407260037, 30031942012227933219100853982463211359125974731460998393] : List ℕ).prod = 9^101+1 by decide +kernel]
  · apply aux [2, 5, 5, 5, 5, 101, 1181, 3001, 8501, 394201, 61070817601, 124254307278001, 16758435627223658802353128980509765910556138571016687543698189838663420001]
      (rankCons rankP2 (rankCons rankP5 (rankCons rankP5 (rankCons rankP5 (rankCons rankP5 (rankCons rankP101 (rankCons rankP1181 (rankCons rankP3001 (rankCons rankP8501 (rankCons rankP394201 (rankCons rankP61070817601 (rankCons rankP124254307278001 (rankCons rankP16758435627223658802353128980509765910556138571016687543698189838663420001 rankNil)))))))))))))
      (by decide +kernel)
    rwa [show ([2, 5, 5, 5, 5, 101, 1181, 3001, 8501, 394201, 61070817601, 124254307278001, 16758435627223658802353128980509765910556138571016687543698189838663420001] : List ℕ).prod = 9^125+1 by decide +kernel]

theorem support_pool {u q : ℕ} (ho : Odd u) (su : u ∣ 9^u+1)
    (hq : q.Prime) (oq : Odd q) (dq : q ∣ 9^u+1) (b : q ≤ 25000000) :
    q ∈ ([5, 101, 1181, 3001, 8501, 62501, 170021, 212501, 394201, 1020101, 1151401, 1224121,
          1250021, 2007701, 4250021, 9375001, 10937501, 17256773, 20402021, 20402521] : List ℕ) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases small : q ≤ 62500
    · rcases small_support ho su hq oq dq small with rfl|rfl|rfl|rfl|rfl <;> decide
    have du := (rank_iff ho).mpr dq
    have hd := prime_rank hq oq ho dq
    have hpos := hq.two_le
    have hle := Nat.le_of_dvd (show 0 < q-1 by omega) hd
    have nd := pos_factor du (by have := Nat.odd_iff.mp ho; omega)
    have d9 := rank_shorten ho dq
    have hi : 5 < orderOf (-(9 : ZMod q)) := by
      by_contra! short
      have := Nat.le_of_dvd (Nat.succ_pos _) d9
      have := Nat.pow_le_pow_right (by decide : 0 < 9) short
      omega
    have hm : orderOf (-(9 : ZMod q)) ∈ ([1, 5, 25, 101, 125, 505, 625, 1181, 2525, 3001, 3125, 5905, 8501, 10201, 12625, 15005,
          15625, 29525, 42505, 51005, 62501, 63125, 75025, 78125, 119281, 147625, 170021, 212501,
          212525, 255025, 303101, 312505, 315625, 375125, 390625, 394201, 596405, 738125, 850105,
          858601, 1020101, 1030301, 1062505, 1062625, 1151401, 1224121, 1250021, 1275125, 1394761,
          1515505, 1562525, 1578125, 1875625, 1953125, 1971005, 2007701, 2982025, 3544181,
          3690625, 4250021, 4250525, 4293005, 5100505, 5151505, 5312525, 5313125, 5757005,
          6120605, 6250105, 6312601, 6375625, 6973805, 7577525, 7812625, 7890625, 9006001,
          9375001, 9378125, 9765625, 9855025, 10038505, 10039681, 10937501, 12047381, 14910125,
          17172121, 17256773, 17720905, 18453125, 20402021, 20402521, 21250105, 21252625,
          21462601, 21465025] : List ℕ) := by
      refine in_ranks nd.ne' (by omega) ?_
      intro l hl ld
      have := Nat.le_of_dvd nd ld
      have lu := ld.trans du
      exact ih l (by omega) hl (odvd ho lu) (lu.trans su) (by omega)
    by_cases big : 505 ≤ orderOf (-(9 : ZMod q))
    · have hh : q^1 ∣ 722447149096785697632907809992979530919063472274289578820317125199676869692164907991936255817288598113041449561145246180775848370020519279213115430529350927076898126806989647673630902845 :=
        in_pool hm big (by omega) (by omega) (by omega) hd (by decide) (by simpa using d9)
      rw [pow_one] at hh
      exact (pool_factors hq (by omega) hh).1 b
    have ht : ∀ d ∈ ([1, 5, 25, 101, 125, 505, 625, 1181, 2525, 3001, 3125, 5905, 8501, 10201, 12625, 15005,
          15625, 29525, 42505, 51005, 62501, 63125, 75025, 78125, 119281, 147625, 170021, 212501,
          212525, 255025, 303101, 312505, 315625, 375125, 390625, 394201, 596405, 738125, 850105,
          858601, 1020101, 1030301, 1062505, 1062625, 1151401, 1224121, 1250021, 1275125, 1394761,
          1515505, 1562525, 1578125, 1875625, 1953125, 1971005, 2007701, 2982025, 3544181,
          3690625, 4250021, 4250525, 4293005, 5100505, 5151505, 5312525, 5313125, 5757005,
          6120605, 6250105, 6312601, 6375625, 6973805, 7577525, 7812625, 7890625, 9006001,
          9375001, 9378125, 9765625, 9855025, 10038505, 10039681, 10937501, 12047381, 14910125,
          17172121, 17256773, 17720905, 18453125, 20402021, 20402521, 21250105, 21252625,
          21462601, 21465025] : List ℕ), 5 < d → d < 505 → d=25 ∨ d=101 ∨ d=125 := by decide +kernel
    apply short_members hq (by omega) b
    rcases ht _ hm hi (by omega) with h|h|h
    · exact Or.inl (h ▸ d9)
    · exact Or.inr (Or.inl (h ▸ d9))
    · exact Or.inr (Or.inr (h ▸ d9))

theorem bound_pool {u p d : ℕ} (ho : Odd u) (su : u ∣ 9^u+1)
    (hp : p.Prime) (bp : 62500 < p) (du : d ∣ u) (hd : 4*d ∣ p-1)
    (dp : p^2 ∣ 9^d+1) (big : 505 ≤ d) : 100000000 < p := by
  by_contra! sm
  have bd := Nat.le_of_dvd (by omega : 0 < p-1) hd
  have hm : d ∈ ([1, 5, 25, 101, 125, 505, 625, 1181, 2525, 3001, 3125, 5905, 8501, 10201, 12625, 15005,
          15625, 29525, 42505, 51005, 62501, 63125, 75025, 78125, 119281, 147625, 170021, 212501,
          212525, 255025, 303101, 312505, 315625, 375125, 390625, 394201, 596405, 738125, 850105,
          858601, 1020101, 1030301, 1062505, 1062625, 1151401, 1224121, 1250021, 1275125, 1394761,
          1515505, 1562525, 1578125, 1875625, 1953125, 1971005, 2007701, 2982025, 3544181,
          3690625, 4250021, 4250525, 4293005, 5100505, 5151505, 5312525, 5313125, 5757005,
          6120605, 6250105, 6312601, 6375625, 6973805, 7577525, 7812625, 7890625, 9006001,
          9375001, 9378125, 9765625, 9855025, 10038505, 10039681, 10937501, 12047381, 14910125,
          17172121, 17256773, 17720905, 18453125, 20402021, 20402521, 21250105, 21252625,
          21462601, 21465025] : List ℕ) := by
    refine in_ranks (by omega) (by omega) ?_
    intro l hl ld
    have := Nat.le_of_dvd (by omega : 0 < d) ld
    have lu := ld.trans du
    exact support_pool ho su hl (odvd ho lu) (lu.trans su) (by omega)
  have no := in_pool hm big (by omega) bp sm hd le_rfl dp
  exact (pool_factors hp bp ((dvd_pow_self p (by decide : 2 ≠ 0)).trans no)).2 no

theorem rank_cut {u p d : ℕ} (ho : Odd u) (su : u ∣ 9^u+1)
    (hp : p.Prime) (ne : p ≠ 5) (du : d ∣ u)
    (hd : p^2 ∣ 9^d+1) : 505 ≤ d := by
  by_contra! small
  have pos := pos_factor du (by have := Nat.odd_iff.mp ho; omega)
  have mem : d ∈ ([1, 5, 25, 101, 125, 505, 625, 1181, 2525, 3001, 3125, 5905, 8501, 10201, 12625, 15005,
          15625, 29525, 42505, 51005, 62501, 63125, 75025, 78125, 119281, 147625, 170021, 212501,
          212525, 255025, 303101, 312505, 315625, 375125, 390625, 394201, 596405, 738125, 850105,
          858601, 1020101, 1030301, 1062505, 1062625, 1151401, 1224121, 1250021, 1275125, 1394761,
          1515505, 1562525, 1578125, 1875625, 1953125, 1971005, 2007701, 2982025, 3544181,
          3690625, 4250021, 4250525, 4293005, 5100505, 5151505, 5312525, 5313125, 5757005,
          6120605, 6250105, 6312601, 6375625, 6973805, 7577525, 7812625, 7890625, 9006001,
          9375001, 9378125, 9765625, 9855025, 10038505, 10039681, 10937501, 12047381, 14910125,
          17172121, 17256773, 17720905, 18453125, 20402021, 20402521, 21250105, 21252625,
          21462601, 21465025] : List ℕ) := by
    refine in_ranks pos.ne' (by omega) ?_
    intro q hq h
    have := Nat.le_of_dvd pos h
    have qu := h.trans du
    exact support_pool ho su hq (odvd ho qu) (qu.trans su) (by omega)
  have options : ∀ i ∈ ([1, 5, 25, 101, 125, 505, 625, 1181, 2525, 3001, 3125, 5905, 8501, 10201, 12625, 15005,
          15625, 29525, 42505, 51005, 62501, 63125, 75025, 78125, 119281, 147625, 170021, 212501,
          212525, 255025, 303101, 312505, 315625, 375125, 390625, 394201, 596405, 738125, 850105,
          858601, 1020101, 1030301, 1062505, 1062625, 1151401, 1224121, 1250021, 1275125, 1394761,
          1515505, 1562525, 1578125, 1875625, 1953125, 1971005, 2007701, 2982025, 3544181,
          3690625, 4250021, 4250525, 4293005, 5100505, 5151505, 5312525, 5313125, 5757005,
          6120605, 6250105, 6312601, 6375625, 6973805, 7577525, 7812625, 7890625, 9006001,
          9375001, 9378125, 9765625, 9855025, 10038505, 10039681, 10937501, 12047381, 14910125,
          17172121, 17256773, 17720905, 18453125, 20402021, 20402521, 21250105, 21252625,
          21462601, 21465025] : List ℕ), i < 505 → i ∣ 25 ∨ i=101 ∨ i=125 := by decide +kernel
  rcases options d mem small with h|h|h
  · exact rank_not25 hp ne ((rank_iff (by decide : Odd 25)).mp
      (((rank_iff (odvd ho du)).mpr hd).trans h))
  · exact rank_not101 hp ne (h ▸ hd)
  · exact rank_not125 hp ne (h ▸ hd)

/-! The geometric sums forced by perfect powers -/

theorem perfect_index {x m u : ℕ} (ho : Odd u) (su : u ∣ 9^u+1)
    (e : x^m=4*u+1) (sk : x^m ∣ 9^u+1) (c : u%3=1) :
    x%96=5 ∧ m%8=1 := by
  have u24 : u%24=1 := by have := divisor_class ho ho su; omega
  have up : 0 < u := by omega
  have mn : m ≠ 0 := by rintro rfl; rw [pow_zero] at e; omega
  have dx : x ∣ x^m := dvd_pow_self _ mn
  have k24 : x^m%24=5 := by omega
  have ko : Odd (x^m) := Nat.odd_iff.mpr (by omega)
  have hc := divisor_class (odvd ko dx) ho (dx.trans sk)
  have xc : x%24=5 := by
    rcases hc with h | h
    · rw [Nat.pow_mod,h,one_pow] at k24
      omega
    · exact h
  have hdiv := Nat.sub_one_dvd_pow_sub_one x m
  rw [e,Nat.add_sub_cancel] at hdiv
  have w : (x-1)/4 ∣ u := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4)
    rwa [show 4*((x-1)/4)=x-1 by omega]
  have hv := divisor_class (odvd ho w) ho (w.trans su)
  have x96 : x%96=5 := by omega
  refine ⟨x96, ?_⟩
  have h8 : (5:ℕ)^8 ≡ 1 [MOD 96] := by decide
  have hm : 5^m ≡ 5^(m%8) [MOD 96] := by
    have h := (h8.pow (m/8)).mul_left (5^(m%8))
    rwa [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at h
  have hx : x ≡ 5 [MOD 96] := x96
  have h5 : 5^(m%8)%96=5 := by
    have he := (hx.pow m).trans hm
    change x^m%96 = 5^(m%8)%96 at he
    omega
  have ht : ∀ i : Fin 8, 5^i.val%96=5 → i.val=1 := by decide
  exact ht ⟨m%8,by omega⟩ h5

theorem perfect_divisors {x m u : ℕ} (ho : Odd u) (su : u ∣ 9^u+1)
    (e : x^m=4*u+1) (sk : x^m ∣ 9^u+1) (c : u%3=1)
    {j : ℕ} (h : j ∣ m) : j%8=1 := by
  obtain ⟨a, ha⟩ := h
  rw [ha, mul_comm j, pow_mul] at e sk
  exact (perfect_index ho su e sk c).2

theorem perfect_large {x m u : ℕ} (ho : Odd u) (su : u ∣ 9^u+1)
    (e : x^m=4*u+1) (sk : x^m ∣ 9^u+1) (c : u%3=1)
    (hm : 1 < m) : 17 ≤ m := by
  have h := perfect_divisors ho su e sk c (dvd_refl m)
  by_contra! small
  have h9 : m=9 := by omega
  have := perfect_divisors ho su e sk c (show 3 ∣ m by omega)
  omega

theorem prime_power_factor {x l q : ℕ} (hl : l.Prime) (hq : q.Prime)
    (hx : 1 < x) (hd : q ∣ ∑ i ∈ Finset.range l, x^i) :
    (l = q ∧ q ∣ x-1) ∨ l ∣ q-1 := by
  let : Fact l.Prime := ⟨hl⟩
  let : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  by_cases hx1 : (x : ZMod q) = 1
  · rw [hx1, one_geom_sum, ZMod.natCast_eq_zero_iff] at hz
    have hxq : 1 ≡ x [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using hx1.symm)
    exact Or.inl ⟨((Nat.prime_dvd_prime_iff_eq hq hl).mp hz).symm,
      (Nat.modEq_iff_dvd' hx.le).mp hxq⟩
  · have pw : (x:ZMod q)^l=1 := by
      have := geom_sum_mul (x:ZMod q) l
      rw [hz, zero_mul] at this
      exact sub_eq_zero.mp this.symm
    have ne : (x:ZMod q) ≠ 0 := by
      intro h
      rw [h,zero_pow hl.ne_zero] at pw
      exact zero_ne_one pw
    right
    rw [← orderOf_eq_prime pw hx1]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ne)

theorem primitive_factor {x l : ℕ} (hl : l.Prime) (ol : Odd l) (hx : 1 < x)
    (lg : l < ∑ i ∈ Finset.range l, x^i) :
    ∃ q : ℕ, q.Prime ∧ q ∣ ∑ i ∈ Finset.range l, x^i ∧ l ∣ q-1 := by
  let G := ∑ i ∈ Finset.range l, x^i
  have lp := hl.two_le
  have hg : l < G := lg
  by_contra! h
  have all : ∀ q : ℕ, q.Prime → q ∣ G → l=q ∧ q ∣ x-1 := by
    intro q hq dq
    exact (prime_power_factor hl hq hx dq).resolve_right (h q hq dq)
  have ge : G=l^G.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro q hq dq
    exact (all q hq dq).1.symm
  have ll : l^2 ∣ G := by
    have big : 2 ≤ G.primeFactorsList.length := by
      by_contra! small
      have hh := Nat.pow_le_pow_right hl.pos (show G.primeFactorsList.length ≤ 1 by omega)
      rw [pow_one,← ge] at hh
      omega
    exact ge.symm ▸ (pow_dvd_pow l big)
  obtain ⟨b,hb⟩ := (all l hl ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans ll)).2
  have e : (x:ℤ) = 1+(l:ℤ)*b := by exact_mod_cast (show x=1+l*b by omega)
  have y := odd_sq_dvd_geom_sum₂_sub (1:ℤ) b ol
  rw [← e] at y
  simp only [one_pow,mul_one] at y
  have gl : (l:ℤ)^2 ∣ (G:ℤ) := by exact_mod_cast ll
  have zz : (l:ℤ)^2 ∣ (G:ℤ) - (l:ℤ) := by simpa [G] using y
  have dz := dvd_sub gl zz
  rw [sub_sub_cancel] at dz
  have dd : l^2 ∣ l := by exact_mod_cast dz
  have := Nat.le_of_dvd hl.pos dd
  nlinarith

set_option maxRecDepth 16000 in
theorem large_index {l q : ℕ} (hl : l.Prime) (cl : l%8=1)
    (hq : q∈([5, 101, 1181, 3001, 8501, 62501, 170021, 212501, 394201, 1020101, 1151401, 1224121,
          1250021, 2007701, 4250021, 9375001, 10937501, 17256773, 20402021, 20402521] : List ℕ)) (dq : l ∣ q-1) : l=17 ∨ l=73 ∨ l=281 := by
  let L : List ℕ := [2,3,5,7,13,17,19,59,73,101,281,1181,8501,62501,170021,212501,1020101]
  have all : ∀ t ∈ L, t.Prime := by
    intro t ht
    have hc : ∀ a ∈ L, (a ≤ 281 ∧ a.Prime) ∨
        (281 < a ∧ a ≤ 1020101 ∧ a.gcd (Nat.factorial 1010) = 1) := by
      dsimp only [L]
      decide +kernel
    rcases hc t ht with h|⟨h,b,hg⟩
    · exact h.2
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro i hi ib d
    have ih : i ≤ 1010 := ib.trans ((Nat.sqrt_le_sqrt b).trans (by decide +kernel))
    have gg := Nat.dvd_gcd d (Nat.dvd_factorial (by omega : 0 < i) ih)
    rw [hg] at gg
    have := Nat.eq_one_of_dvd_one gg
    omega
  have table : ∀ y ∈ ([5, 101, 1181, 3001, 8501, 62501, 170021, 212501, 394201, 1020101, 1151401, 1224121,
          1250021, 2007701, 4250021, 9375001, 10937501, 17256773, 20402021, 20402521] : List ℕ), y-1 ∣ L.prod^8 := by dsimp only [L]; decide +kernel
  have dl := hl.dvd_of_dvd_pow (dq.trans (table q hq))
  have mem := mem_list_primes_of_dvd_prod hl.prime (fun t ht => (all t ht).prime) dl
  have test : ∀ t ∈ L, t%8=1 → t=17 ∨ t=73 ∨ t=281 := by dsimp only [L]; decide +kernel
  exact test l mem cl

theorem root_prime {l a x : ℕ} (hl : l.Prime) (ha : a.Prime)
    (hn : ¬ l ∣ a-1) (e : (x:ZMod a)^l=1) : (x:ZMod a)=1 := by
  let : Fact a.Prime := ⟨ha⟩
  let : Fact l.Prime := ⟨hl⟩
  by_contra nx
  have ne : (x:ZMod a) ≠ 0 := by
    intro h
    rw [h,zero_pow hl.ne_zero] at e
    exact zero_ne_one e
  apply hn
  rw [← orderOf_eq_prime e nx]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ne)

theorem order_1181 {u : ℕ} (ho : Odd u) (dv : 17256773 ∣ 9^u+1) : 1181 ∣ u := by
  have he : orderOf (-(9 : ZMod 17256773)) ∣ 1181 :=
    (rank_iff (by decide : Odd 1181)).mpr (by decide +kernel)
  have hp : Nat.Prime 1181 := rankP1181
  have hr : orderOf (-(9 : ZMod 17256773)) = 1181 := by
    rcases (Nat.dvd_prime hp).mp he with h|h
    · have := rank_shorten ho dv
      rw [h] at this
      exact (by decide : ¬17256773 ∣ 9^1+1) this |>.elim
    · exact h
  rw [← hr]
  exact (rank_iff ho).mpr dv

theorem geo_residue {u x l a : ℕ} (hl : l.Prime) (ha : a.Prime)
    (e : x^l=4*u+1) (au : a ∣ u) (hn : ¬l ∣ a-1)
    (h : ∀ t : ℕ, t.Prime → t ∣ ∑ i ∈ Finset.range l, x^i → t%a=1)
    (nz : (∑ i ∈ Finset.range l, x^i) ≠ 0) : l%a=1 := by
  let G := ∑ i ∈ Finset.range l, x^i
  have aux (b : ℕ) (nb : b ≠ 0) (db : b ∣ G) : b%a=1 := by
    induction b using induction_on_primes with
    | zero => contradiction
    | one => exact Nat.mod_eq_of_lt ha.two_le
    | prime_mul t n ht ih =>
      have hn := ih (by rintro rfl; simp at nb) ((Nat.dvd_mul_left n t).trans db)
      have tc := h t ht ((Nat.dvd_mul_right t n).trans db)
      rw [Nat.mul_mod,tc,hn,one_mul,Nat.mod_eq_of_lt ha.two_le]
  have g1 : G ≡ 1 [MOD a] := by
    change G%a=1%a
    rw [Nat.mod_eq_of_lt ha.two_le,aux G nz (dvd_refl _)]
  have eg : (G:ZMod a)=1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr g1
  have ex : (x:ZMod a)^l=1 := by
    rw [← Nat.cast_pow,e]
    push_cast
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr au,mul_zero,zero_add]
  dsimp [G] at eg
  push_cast at eg
  rw [root_prime hl ha hn ex,one_geom_sum] at eg
  have res := (ZMod.natCast_eq_natCast_iff l 1 a).mp (by simpa using eg)
  change l%a=1%a at res
  rwa [Nat.mod_eq_of_lt ha.two_le] at res

theorem large_geometric {u x l : ℕ} (ho : Odd u) (su : u ∣ 9^u+1)
    (hl : l.Prime) (e : x^l=4*u+1) (sk : x^l ∣ 9^u+1)
    (c : u%3=1) (f : 5 ∣ u) :
    ∃ q : ℕ, q.Prime ∧ q ∣ u ∧ 25000000 < q ∧ l ∣ q-1 ∧
      q ∣ ∑ i ∈ Finset.range l, x^i := by
  obtain ⟨cx,cl⟩ := perfect_index ho su e sk c
  have hx : 1 < x := by omega
  have ol : Odd l := Nat.odd_iff.mpr (by omega)
  have lg : l < ∑ i ∈ Finset.range l, x^i := by
    have a := hl.two_le
    have lt : (∑ _i ∈ Finset.range l, (1:ℕ)) < ∑ i ∈ Finset.range l, x^i := by
      apply Finset.sum_lt_sum
      · intro i _
        exact pow_pos (by omega : 0 < x) i
      · exact ⟨1, Finset.mem_range.mpr a, by simpa using hx⟩
    simpa using lt
  let G := ∑ i ∈ Finset.range l, x^i
  have gu : G ∣ u := by
    have eq := geom_sum_mul_add (x-1) l
    rw [Nat.sub_add_cancel hx.le, e, Nat.add_right_cancel_iff] at eq
    refine ⟨(x-1)/4, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) ?_⟩
    rw [mul_left_comm 4, show 4*((x-1)/4)=x-1 by omega]
    exact eq.symm
  by_contra! bad
  have small (q : ℕ) (hq : q.Prime) (dq : q ∣ G) (lq : l ∣ q-1) :
      q ∈ ([5, 101, 1181, 3001, 8501, 62501, 170021, 212501, 394201, 1020101, 1151401, 1224121,
          1250021, 2007701, 4250021, 9375001, 10937501, 17256773, 20402021, 20402521] : List ℕ) := by
    have qu := dq.trans gu
    have low : q ≤ 25000000 := by
      by_contra! big
      exact bad q hq qu big lq dq
    exact support_pool ho su hq (odvd ho qu) (qu.trans su) low
  obtain ⟨q,hq,dq,lq⟩ := primitive_factor hl ol hx lg
  have el := large_index hl cl (small q hq dq lq) lq
  have ne : ¬ l ∈ ([5, 101, 1181, 3001, 8501, 62501, 170021, 212501, 394201, 1020101, 1151401, 1224121,
          1250021, 2007701, 4250021, 9375001, 10937501, 17256773, 20402021, 20402521] : List ℕ) := by rcases el with h|h|h <;> rw [h] <;> decide
  have forAll (t : ℕ) (ht : t.Prime) (dt : t ∣ G) : t ∈ ([5, 101, 1181, 3001, 8501, 62501, 170021, 212501, 394201, 1020101, 1151401, 1224121,
          1250021, 2007701, 4250021, 9375001, 10937501, 17256773, 20402021, 20402521] : List ℕ) ∧ l ∣ t-1 := by
    rcases prime_power_factor hl ht hx dt with h|h
    · have tu := dt.trans gu
      have := support_pool ho su ht (odvd ho tu) (tu.trans su) (by omega)
      exact (ne (h.1.symm ▸ this)).elim
    · exact ⟨small t ht dt h, h⟩
  have nz : G ≠ 0 := by dsimp [G]; omega
  by_cases hl281 : l = 281
  · have only : ∀ t ∈ ([5, 101, 1181, 3001, 8501, 62501, 170021, 212501, 394201, 1020101, 1151401, 1224121,
          1250021, 2007701, 4250021, 9375001, 10937501, 17256773, 20402021, 20402521] : List ℕ), 281 ∣ t-1 → t=17256773 := by decide +kernel
    have selected (t : ℕ) (ht : t.Prime) (dt : t ∣ G) : t=17256773 := by
      obtain ⟨tm,td⟩ := forAll t ht dt
      rw [hl281] at td
      exact only t tm td
    have dv := (dq.trans gu).trans su
    rw [selected q hq dq] at dv
    have au := order_1181 ho dv
    have rr := geo_residue hl rankP1181 e au (by rw [hl281]; decide)
      (fun t ht dt => by rw [selected t ht dt]) nz
    omega
  · have only : ∀ t ∈ ([5, 101, 1181, 3001, 8501, 62501, 170021, 212501, 394201, 1020101, 1151401, 1224121,
          1250021, 2007701, 4250021, 9375001, 10937501, 17256773, 20402021, 20402521] : List ℕ), (17 ∣ t-1 ∨ 73 ∣ t-1) → t%5=1 := by decide +kernel
    have rest (t : ℕ) (ht : t.Prime) (dt : t ∣ G) : t%5=1 := by
      obtain ⟨tm,td⟩ := forAll t ht dt
      apply only t tm
      rcases el with h|h|h
      · exact Or.inl (h ▸ td)
      · exact Or.inr (h ▸ td)
      · contradiction
    have rr := geo_residue hl rankP5 e f (by intro h; have := Nat.le_of_dvd (by decide : 0 < 5-1) h; omega) rest nz
    omega

-- Removing an arbitrary prime power from a geometric sum yields a
-- congruence in which the original base x no longer occurs.
theorem geo_loss {u x l t j R : ℕ}
    (ho : Odd u) (su : u ∣ 9^u+1)
    (e : x^l=4*u+1) (sk : x^l ∣ 9^u+1) (c : u%3=1)
    (ht : t.Prime) (tu : t ∣ u)
    (eq : ∑ i ∈ Finset.range l, x^i = t^j*R) :
    R*l ≡ R^2 [MOD orderOf (-(9 : ZMod t))] := by
  let G := ∑ i ∈ Finset.range l, x^i
  have cx := (perfect_index ho su e sk c).1
  have hx : 1 ≤ x := by omega
  have ge : G*(x-1) = 4*u := by
    have gg := geom_sum_mul_add (x-1) l
    rw [Nat.sub_add_cancel hx,e,Nat.add_right_cancel_iff] at gg
    exact gg
  have dt := tu.trans su
  have dp := prime_rank ht (odvd ho tu) ho dt
  have d := (Nat.dvd_mul_left _ _).trans dp
  have rt : Nat.Coprime (orderOf (-(9 : ZMod t))) t := by
    apply (ht.coprime_iff_not_dvd.mpr _).symm
    intro h
    have := ht.two_le
    have := Nat.le_of_dvd (show 0 < t-1 by omega) (h.trans d)
    omega
  have dr : orderOf (-(9 : ZMod t)) ∣ R*(x-1) := by
    have du := (rank_iff ho).mpr dt
    have dd : orderOf (-(9 : ZMod t)) ∣ 4*u := dvd_mul_of_dvd_right du _
    rw [← ge,show G=t^j*R from eq,mul_assoc] at dd
    exact (rt.pow_right j).dvd_of_dvd_mul_left dd
  have gx : (G:ZMod (x-1))=l := by
    have h1 : (x:ZMod (x-1))=1 := by
      have hh := (Nat.modEq_iff_dvd' hx).mpr (dvd_refl (x-1))
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh.symm
    dsimp [G]
    push_cast
    rw [h1,one_geom_sum]
  have rG : R*l ≡ R*G [MOD orderOf (-(9 : ZMod t))] := by
    have gh : l ≡ G [MOD x-1] := (ZMod.natCast_eq_natCast_iff _ _ _).mp gx.symm
    exact (gh.mul_left' R).of_dvd dr
  have ht1 : 1 ≡ t [MOD orderOf (-(9 : ZMod t))] := (Nat.modEq_iff_dvd' (ht.two_le.trans' (by decide))).mpr d
  have h := ((ht1.pow j).mul_right R).mul_left R
  rw [one_pow,one_mul,← sq] at h
  rw [show G=t^j*R from eq] at rG
  exact rG.trans h.symm

theorem high_exp {x l t j d : ℕ} (bx : 100000000 < x) (hl : 1 < l)
    (dp : 0 < d) (dl : 8*d ∣ l-1) (td : t ∣ 9^d+1) (ot : Odd t)
    (eq : ∑ i ∈ Finset.range l, x^i = t^j) : 68 ≤ j ∧ 67*(l-1) < 8*j*d := by
  have lo : x^(l-1) ≤ t^j := by
    rw [←eq,show l=l-1+1 by omega,geom_sum_succ']
    rw [Nat.add_sub_cancel]
    omega
  have bd := Nat.le_of_dvd (by omega : 0 < l-1) dl
  have lt : t ≤ 9^d := by
    have le := Nat.le_of_dvd (Nat.succ_pos _) td
    have ne : t ≠ 9^d+1 := by
      intro he
      have ev : Even t := by
        rw [he]
        exact (show Odd (9^d:ℕ) from (by decide : Odd (9:ℕ)).pow).add_odd odd_one
      exact (Nat.not_even_iff_odd.mpr ot) ev
    omega
  have top : 67*(l-1) < 8*j*d := by
    have small := Nat.pow_lt_pow_left (by decide : 9^67 < (100000000:ℕ)^8)
      (show l-1 ≠ 0 by omega)
    have le := ((Nat.pow_le_pow_left bx.le (l-1)).trans lo).trans (Nat.pow_le_pow_left lt j)
    have pw := Nat.pow_le_pow_left le 8
    rw [pow_right_comm (100000000:ℕ)] at pw
    have hh := small.trans_le pw
    rw [← pow_mul,← pow_mul,← pow_mul,show d*(j*8)=8*j*d by ring] at hh
    by_contra! hnot
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 9) hnot)) hh
  refine ⟨?_,top⟩
  by_contra! sm
  have := Nat.mul_le_mul_right d (show 8*j ≤ 8*67 by omega)
  omega

-- The index l has to divide t-1 as well as being 1 modulo 8R(t).
set_option maxRecDepth 12000 in
theorem no_small_index {t l d : ℕ}
    (ht : t.Prime) (bt : 25000000 < t)
    (hl : l.Prime) (lt : l ∣ t-1) (dl : 8*d ∣ l-1)
    (dm : d ∈ ([1, 5, 25, 101, 125, 505, 625, 1181, 2525, 3001, 3125, 5905, 8501, 10201, 12625, 15005,
          15625, 29525, 42505, 51005, 62501, 63125, 75025, 78125, 119281, 147625, 170021, 212501,
          212525, 255025, 303101, 312505, 315625, 375125, 390625, 394201, 596405, 738125, 850105,
          858601, 1020101, 1030301, 1062505, 1062625, 1151401, 1224121, 1250021, 1275125, 1394761,
          1515505, 1562525, 1578125, 1875625, 1953125, 1971005, 2007701, 2982025, 3544181,
          3690625, 4250021, 4250525, 4293005, 5100505, 5151505, 5312525, 5313125, 5757005,
          6120605, 6250105, 6312601, 6375625, 6973805, 7577525, 7812625, 7890625, 9006001,
          9375001, 9378125, 9765625, 9855025, 10038505, 10039681, 10937501, 12047381, 14910125,
          17172121, 17256773, 17720905, 18453125, 20402021, 20402521, 21250105, 21252625,
          21462601, 21465025] : List ℕ)) (td : t ∣ 9^d+1) : 8081 ≤ l := by
  by_contra! small
  have lp := hl.two_le
  have bound := Nat.le_of_dvd (show 0 < l-1 by omega) dl
  have high : 5 < d := by
    by_contra! low
    have := Nat.le_of_dvd (Nat.succ_pos _) td
    have := Nat.pow_le_pow_right (by decide : 0 < 9) low
    omega
  have opts : ∀ a ∈ ([1, 5, 25, 101, 125, 505, 625, 1181, 2525, 3001, 3125, 5905, 8501, 10201, 12625, 15005,
          15625, 29525, 42505, 51005, 62501, 63125, 75025, 78125, 119281, 147625, 170021, 212501,
          212525, 255025, 303101, 312505, 315625, 375125, 390625, 394201, 596405, 738125, 850105,
          858601, 1020101, 1030301, 1062505, 1062625, 1151401, 1224121, 1250021, 1275125, 1394761,
          1515505, 1562525, 1578125, 1875625, 1953125, 1971005, 2007701, 2982025, 3544181,
          3690625, 4250021, 4250525, 4293005, 5100505, 5151505, 5312525, 5313125, 5757005,
          6120605, 6250105, 6312601, 6375625, 6973805, 7577525, 7812625, 7890625, 9006001,
          9375001, 9378125, 9765625, 9855025, 10038505, 10039681, 10937501, 12047381, 14910125,
          17172121, 17256773, 17720905, 18453125, 20402021, 20402521, 21250105, 21252625,
          21462601, 21465025] : List ℕ), 5 < a → a ≤ 1009 →
      a=25 ∨ a=101 ∨ a=125 ∨ a=505 ∨ a=625 := by decide +kernel
  obtain ⟨j,hj⟩ := dl
  have aux (L : List ℕ) (pr : ∀ q ∈ L, Nat.Prime q)
      (s : ℕ) (dv : t ∣ L.prod)
      (test : ∀ q ∈ L, 25000000 < q → ∀ i : Fin 41, 0 < i.val →
        8*s*i.val+1 < 8081 → ¬ (8*s*i.val+1) ∣ q-1) (ej : l-1=8*s*j) (lo : 0 < j) (hi : j < 41) : False := by
    have tm := mem_list_primes_of_dvd_prod ht.prime (fun a ha => (pr a ha).prime) dv
    have x := test _ tm bt ⟨j,hi⟩ lo
    apply x (show 8*s*j+1 < 8081 by omega)
    change 8*s*j+1 ∣ t-1
    rwa [show 8*s*j+1=l by omega]
  rcases opts _ dm high (by omega) with h|h|h|h|h <;> subst d
  · refine aux [2, 5, 5, 5, 101, 1181, 394201, 61070817601]
      (rankCons rankP2 (rankCons rankP5 (rankCons rankP5 (rankCons rankP5 (rankCons rankP101 (rankCons rankP1181 (rankCons rankP394201 (rankCons rankP61070817601 rankNil)))))))) 25 ?_ (by decide +kernel) hj (by omega) (by omega)
    rwa [show ([2, 5, 5, 5, 101, 1181, 394201, 61070817601] : List ℕ).prod = 9^25+1 by decide +kernel]
  · refine aux [2, 5, 1189912513, 69531972955397, 96207837407260037, 30031942012227933219100853982463211359125974731460998393]
      (rankCons rankP2 (rankCons rankP5 (rankCons rankP1189912513 (rankCons rankP69531972955397 (rankCons rankP96207837407260037 (rankCons rankP30031942012227933219100853982463211359125974731460998393 rankNil)))))) 101 ?_ (by decide +kernel) hj (by omega) (by omega)
    rwa [show ([2, 5, 1189912513, 69531972955397, 96207837407260037, 30031942012227933219100853982463211359125974731460998393] : List ℕ).prod = 9^101+1 by decide +kernel]
  · refine aux [2, 5, 5, 5, 5, 101, 1181, 3001, 8501, 394201, 61070817601, 124254307278001, 16758435627223658802353128980509765910556138571016687543698189838663420001]
      (rankCons rankP2 (rankCons rankP5 (rankCons rankP5 (rankCons rankP5 (rankCons rankP5 (rankCons rankP101 (rankCons rankP1181 (rankCons rankP3001 (rankCons rankP8501 (rankCons rankP394201 (rankCons rankP61070817601 (rankCons rankP124254307278001 (rankCons rankP16758435627223658802353128980509765910556138571016687543698189838663420001 rankNil))))))))))))) 125 ?_ (by decide +kernel) hj (by omega) (by omega)
    rwa [show ([2, 5, 5, 5, 5, 101, 1181, 3001, 8501, 394201, 61070817601, 124254307278001, 16758435627223658802353128980509765910556138571016687543698189838663420001] : List ℕ).prod = 9^125+1 by decide +kernel]
  · have eq : l=4041 := by omega
    rw [eq] at hl
    exact (by decide +kernel : ¬ Nat.Prime 4041) hl
  · have eq : l=5001 := by omega
    rw [eq] at hl
    exact (by decide +kernel : ¬ Nat.Prime 5001) hl

theorem single_power {u x l t j : ℕ}
    (ho : Odd u) (su : u ∣ 9^u+1) (hl : l.Prime)
    (e : x^l=4*u+1) (sk : x^l ∣ 9^u+1) (c : u%3=1) (f : 5 ∣ u)
    (hx : 100000000 < x) (ht : t.Prime)
    (eq : ∑ i ∈ Finset.range l, x^i = t^j) :
    8081 ≤ l ∧ 68 ≤ j ∧ 67*(l-1) < 8*j*orderOf (-(9 : ZMod t)) := by
  obtain ⟨q,hq,qu,bq,lq,dq⟩ := large_geometric ho su hl e sk c f
  rw [eq] at dq
  have qt := (Nat.prime_dvd_prime_iff_eq hq ht).mp (hq.dvd_of_dvd_pow dq)
  subst q
  have hr := geo_loss ho su e sk c ht qu
    (show ∑ i ∈ Finset.range l, x^i = t^j*1 by rw [mul_one]; exact eq)
  rw [one_mul,one_pow] at hr
  have dl := (Nat.modEq_iff_dvd' (by have := hl.two_le; omega : 1 ≤ l)).mp hr.symm
  have dt := qu.trans su
  have du := (rank_iff ho).mpr dt
  have od := odvd ho du
  have dp := pos_factor du (by omega)
  have c8 := (perfect_index ho su e sk c).2
  have cop : Nat.Coprime 8 (orderOf (-(9 : ZMod t))) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by have := Nat.odd_iff.mp od; omega)).pow_left 3
  have ld := cop.mul_dvd_of_dvd_of_dvd (show 8 ∣ l-1 by omega) dl
  have td := rank_shorten ho dt
  have lp := hl.two_le
  refine ⟨?_,high_exp hx lp dp ld td (odvd ho qu) eq⟩
  by_cases b : 25000000 < orderOf (-(9 : ZMod t))
  · have := Nat.le_of_dvd (by omega : 0 < l-1) ld
    omega
  have dm : orderOf (-(9 : ZMod t)) ∈ ([1, 5, 25, 101, 125, 505, 625, 1181, 2525, 3001, 3125, 5905, 8501, 10201, 12625, 15005,
          15625, 29525, 42505, 51005, 62501, 63125, 75025, 78125, 119281, 147625, 170021, 212501,
          212525, 255025, 303101, 312505, 315625, 375125, 390625, 394201, 596405, 738125, 850105,
          858601, 1020101, 1030301, 1062505, 1062625, 1151401, 1224121, 1250021, 1275125, 1394761,
          1515505, 1562525, 1578125, 1875625, 1953125, 1971005, 2007701, 2982025, 3544181,
          3690625, 4250021, 4250525, 4293005, 5100505, 5151505, 5312525, 5313125, 5757005,
          6120605, 6250105, 6312601, 6375625, 6973805, 7577525, 7812625, 7890625, 9006001,
          9375001, 9378125, 9765625, 9855025, 10038505, 10039681, 10937501, 12047381, 14910125,
          17172121, 17256773, 17720905, 18453125, 20402021, 20402521, 21250105, 21252625,
          21462601, 21465025] : List ℕ) := by
    refine in_ranks dp.ne' (by omega) ?_
    intro a ha ad
    have au := ad.trans du
    exact support_pool ho su ha (odvd ho au) (au.trans su)
      ((Nat.le_of_dvd dp ad).trans (by omega))
  exact no_small_index ht bq hl lq ld dm td

/-! Coprime factors and their orders -/

-- A prime power in k has order dividing its underlying prime minus one.
theorem power_order {u p m : ℕ} (ho : Odd u)
    (hp : p.Prime) (cp : u.Coprime p) (mn : 0 < m)
    (h : p^m ∣ 9^u+1) : orderOf (-(9 : ZMod (p^m))) ∣ p-1 := by
  have hr := rank_phi ho h
  rw [Nat.totient_prime_pow hp mn] at hr
  have c := (cp.pow_right (m-1)).of_dvd_left ((rank_iff ho).mpr h)
  exact c.dvd_of_dvd_mul_left hr

theorem strip_power {u p m : ℕ} (ho : Odd u) (su : u ∣ 9^u+1)
    (hp : p.Prime) (e : p^m=4*u+1) (sk : p^m ∣ 9^u+1)
    (c : u%3=1) (hm : 1 < m) :
    17 ≤ m ∧ (∀ j, j ∣ m → j%8=1) ∧ p%96=5 ∧ p^m ∣ 9^((p-1)/4)+1 := by
  have co : u.Coprime (p^m) := by
    rw [e, add_comm, mul_comm 4, Nat.coprime_comm, Nat.coprime_add_mul_left_left]
    exact Nat.coprime_one_left u
  have cp := co.of_dvd_right (dvd_pow_self p (show m ≠ 0 by omega))
  have hc := (perfect_index ho su e sk c).1
  refine ⟨perfect_large ho su e sk c hm, fun j hj => perfect_divisors ho su e sk c hj, hc, ?_⟩
  have hr := power_order ho hp cp (by omega) sk
  have od : Odd ((p-1)/4) := Nat.odd_iff.mpr (by omega)
  have h4 := coprime_four (odvd ho ((rank_iff ho).mpr sk))
  apply (rank_iff od).mp
  apply h4.symm.dvd_of_dvd_mul_left
  rwa [show 4*((p-1)/4)=p-1 by omega]

-- A coprime part can be moved out of the exponent whenever it is
-- already 1 modulo the relevant order.
theorem complement {x y u j : ℕ} (e : x*y=4*u+1)
    (hx : 4*j ∣ x-1) (hx1 : 0 < x) (hj : j ∣ u) : 4*j ∣ y-1 := by
  have hu := Nat.mul_dvd_mul_left 4 hj
  have hy := Nat.dvd_sub hu (dvd_mul_of_dvd_left hx y)
  have eq : (x-1)*y + y = 4*u+1 := by
    rw [← e, Nat.sub_mul, one_mul, Nat.sub_add_cancel]
    exact Nat.le_mul_of_pos_left y hx1
  rwa [show 4*u-(x-1)*y=y-1 by omega] at hy

theorem coprime_index {u x y : ℕ} (e : x*y=4*u+1) : u.Coprime x := by
  have co : u.Coprime (x*y) := by
    rw [e, add_comm, mul_comm 4, Nat.coprime_comm, Nat.coprime_add_mul_left_left]
    exact Nat.coprime_one_left u
  exact co.of_dvd_right (Nat.dvd_mul_right _ _)

theorem power_split {u p k : ℕ} (hp : p.Prime) (sq : p^2 ∣ k)
    (e : k=4*u+1) :
    ∃ m r, k=p^m*r ∧ 2 ≤ m ∧ 0 < r ∧ p.Coprime r := by
  obtain ⟨x,hx⟩ := sq
  have kpos : 0 < k := by omega
  have xpos : x ≠ 0 := by rintro rfl; rw [mul_zero] at hx; omega
  obtain ⟨i,r,nr,ex⟩ := Nat.exists_eq_pow_mul_and_not_dvd xpos p hp.ne_one
  refine ⟨2+i,r,?_,by omega,?_,hp.coprime_iff_not_dvd.mpr nr⟩
  · rw [hx,ex,pow_add,mul_assoc]
  · exact pos_factor (show r ∣ x by rw [ex]; exact Nat.dvd_mul_left _ _) xpos

theorem tail_odd {u p r m : ℕ}
    (e : p^m*r=4*u+1) : Odd r :=
  odvd (show Odd (p^m*r) from Nat.odd_iff.mpr (by omega)) (Nat.dvd_mul_left _ _)

theorem rank_div_predecessor {u p m : ℕ} (ho : Odd u)
    (hp : p.Prime) (op : Odd p) (cp : u.Coprime p) (mn : 0 < m)
    (h : p^m ∣ 9^u+1) : 4 * orderOf (-(9 : ZMod (p^m))) ∣ p-1 := by
  have hd := power_order ho hp cp mn h
  have hf := prime_four hp op ((dvd_pow_self p mn.ne').trans h)
  exact (coprime_four (odvd ho ((rank_iff ho).mpr h))).mul_dvd_of_dvd_of_dvd hf hd

theorem sparse_four {a u : ℕ} (ho : Odd u) (oa : Odd a)
    (ha : 1 < a) (sa : a ∣ 9^u+1) (ca : u.Coprime a)
    (h : ¬orderOf (-(9 : ZMod a)) ∣ a-1) : 16 ∣ a.totient ∧ ¬a.Prime := by
  have hna : ¬a.Prime := by
    intro hp
    have hh := rank_phi ho sa
    rw [Nat.totient_prime hp] at hh
    exact h hh
  let q := a.minFac
  have hq : q.Prime := Nat.minFac_prime (show a ≠ 1 by omega)
  have hx : q ∣ a := Nat.minFac_dvd a
  obtain ⟨m,r,hqr,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show a ≠ 0 by omega) q hq.ne_one
  have hm : 0 < m := by
    by_contra! hm
    rw [show m=0 by omega,pow_zero,one_mul] at e
    exact hqr (e ▸ hx)
  have hr : 1 < r := by
    have rpos := pos_factor (show r ∣ a by rw [e]; exact Nat.dvd_mul_left _ _) (by omega)
    by_contra! le
    rw [show r=1 by omega, mul_one] at e
    have sp : q^m ∣ 9^u+1 := e ▸ sa
    have dd := power_order ho hq (ca.of_dvd_right hx) hm sp
    apply h
    rw [e]
    exact dd.trans (Nat.sub_one_dvd_pow_sub_one q m)
  have qr := (hq.coprime_iff_not_dvd.mpr hqr).pow_left m
  refine ⟨?_,hna⟩
  rw [e, Nat.totient_mul qr]
  have h1 : 4 ∣ (q^m).totient := by
    have four := prime_four hq (odvd oa hx) (hx.trans sa)
    rw [← Nat.totient_prime hq] at four
    exact four.trans (Nat.totient_dvd_of_dvd (dvd_pow_self q hm.ne'))
  have dr : r ∣ a := by rw [e]; exact Nat.dvd_mul_left _ _
  exact Nat.mul_dvd_mul h1 (four_phi hr (odvd oa dr) (dr.trans sa))

theorem common {u p m r : ℕ} (ho : Odd u) (hp : p.Prime) (op : Odd p)
    (e : p^m*r = 4*u+1) (mn : 0 < m)
    (sk : p^m*r ∣ 9^u+1) (cr : p.Coprime r) (pr : orderOf (-(9 : ZMod r)) ∣ r-1) :
    4 * orderOf (-(9 : ZMod (p^m*r))) ∣ r-1 ∧ 4 * orderOf (-(9 : ZMod (p^m*r))) ∣ p^m-1 := by
  have sp := (Nat.dvd_mul_right _ _).trans sk
  have sr := (Nat.dvd_mul_left _ _).trans sk
  have cp := (coprime_index e).of_dvd_right (dvd_pow_self p mn.ne')
  have a := rank_div_predecessor ho hp op cp mn sp
  have b := complement e (a.trans (Nat.sub_one_dvd_pow_sub_one p m))
    (pow_pos hp.pos _) ((rank_iff ho).mpr sp)
  have c : orderOf (-(9 : ZMod (p^m*r))) ∣ r-1 := by
    have cop := cr.pow_left m
    have od := odvd ho (Nat.gcd_dvd_left u (r-1))
    have both : p^m*r ∣ 9^(u.gcd (r-1))+1 := by
      apply cop.mul_dvd_of_dvd_of_dvd
      · exact (rank_iff od).mp (Nat.dvd_gcd ((rank_iff ho).mpr sp) ((Nat.dvd_mul_left _ 4).trans b))
      · exact (rank_iff od).mp (Nat.dvd_gcd ((rank_iff ho).mpr sr) pr)
    exact ((rank_iff od).mpr both).trans (Nat.gcd_dvd_right _ _)
  have h4 : 4 ∣ r-1 := (Nat.dvd_mul_right _ _).trans b
  have h := (coprime_four (odvd ho ((rank_iff ho).mpr sk))).mul_dvd_of_dvd_of_dvd h4 c
  have rp : 0 < r := pos_factor (Nat.dvd_mul_left r (p^m)) (by omega)
  exact ⟨h, complement (by rw [mul_comm]; exact e : r*p^m=4*u+1)
    h rp ((rank_iff ho).mpr sk)⟩

theorem exceptional {u p m r : ℕ} (ho : Odd u) (hp : p.Prime) (op : Odd p)
    (e : p^m*r = 4*u+1) (mn : 0 < m) (hr : 1 < r)
    (sk : p^m*r ∣ 9^u+1) (cr : p.Coprime r) (pr : ¬ orderOf (-(9 : ZMod r)) ∣ r-1) :
    ¬r.Prime ∧ 64 * orderOf (-(9 : ZMod (p^m*r))) ∣ (p-1)*r.totient := by
  have sp := (Nat.dvd_mul_right _ _).trans sk
  have sr := (Nat.dvd_mul_left _ _).trans sk
  have cp := (coprime_index e).of_dvd_right (dvd_pow_self p mn.ne')
  have wr : u.Coprime r := coprime_index (show r*p^m=4*u+1 by rw [mul_comm,e])
  obtain ⟨hf,cn⟩ := sparse_four ho (tail_odd e) hr sr wr pr
  have x := prime_four hp op ((dvd_pow_self _ mn.ne').trans sp)
  have rkdiv := (rank_iff ho).mpr sk
  have hd := rank_phi ho sk
  rw [Nat.totient_mul (cr.pow_left m), Nat.totient_prime_pow hp mn, mul_assoc] at hd
  have z := ((cp.of_dvd_left rkdiv).pow_right (m-1)).dvd_of_dvd_mul_left hd
  have ct : Nat.Coprime 64 (orderOf (-(9 : ZMod (p^m*r)))) := (coprime_four (odvd ho rkdiv)).pow_left 3
  exact ⟨cn,ct.mul_dvd_of_dvd_of_dvd (Nat.mul_dvd_mul x hf) z⟩

-- Test any prime of u using a much smaller exponent, independent of its valuation.
theorem local_test {u : ℕ} (ho : Odd u) (su : u ∣ 9^u+1)
    (q : ℕ) (hq : q.Prime) (qu : q ∣ u) :
    q ∣ 9^(Nat.gcd (u/q) ((q-1)/4))+1 := by
  have oq := odvd ho qu
  have dq := qu.trans su
  have h := prime_rank hq oq ho dq
  have fq := (Nat.dvd_mul_right 4 _).trans h
  have d4 : orderOf (-(9 : ZMod q)) ∣ (q-1)/4 := (Nat.dvd_div_iff_mul_dvd fq).mpr h
  have du := (rank_iff ho).mpr dq
  have nd : ¬ q ∣ orderOf (-(9 : ZMod q)) := by
    intro hv
    have := hq.two_le
    have := Nat.le_of_dvd (show 0 < q-1 by have := hq.two_le; omega)
      (hv.trans ((Nat.dvd_mul_left _ 4).trans h))
    omega
  have de : orderOf (-(9 : ZMod q)) ∣ u/q :=
    (Nat.dvd_div_iff_mul_dvd qu).mpr
      ((hq.coprime_iff_not_dvd.mpr nd).mul_dvd_of_dvd_of_dvd qu du)
  have go := odvd ho ((Nat.gcd_dvd_left (u/q) ((q-1)/4)).trans (Nat.div_dvd_of_dvd qu))
  exact (rank_iff go).mp (Nat.dvd_gcd de d4)

-- No order growth from p to any exact prime power in k.
theorem exact_lift {p m u : ℕ} (hp : p.Prime) (op : Odd p)
    (ho : Odd u) (cp : u.Coprime p) (mn : 0 < m)
    (sk : p^m ∣ 9^u+1) : p^m ∣ 9^(orderOf (-(9 : ZMod p)))+1 := by
  let : Fact p.Prime := ⟨hp⟩
  have sp := (dvd_pow_self p mn.ne').trans sk
  have dp := rank_shorten ho sp
  obtain ⟨z, ez⟩ := (rank_iff ho).mpr sp
  have zu : z ∣ u := by rw [ez]; exact Nat.dvd_mul_left _ _
  have nz := hp.coprime_iff_not_dvd.mp (cp.symm.of_dvd_right zu)
  have notx : ¬p ∣ 9^(orderOf (-(9 : ZMod p))) := by
    intro h
    have hv := Nat.dvd_sub dp h
    rw [Nat.add_sub_cancel_left] at hv
    exact hp.not_dvd_one hv
  have lte := padicValNat.pow_add_pow op dp notx (odvd ho zu)
  rw [one_pow, ← pow_mul, ← ez, padicValNat.eq_zero_of_not_dvd nz, add_zero] at lte
  rw [padicValNat_dvd_iff_le (Nat.succ_ne_zero _), ← lte]
  exact (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mp sk

theorem lift_rank {p m u : ℕ} (hp : p.Prime) (op : Odd p)
    (ho : Odd u) (cp : u.Coprime p) (mn : 0 < m)
    (sk : p^m ∣ 9^u+1) : orderOf (-(9 : ZMod (p^m)))=orderOf (-(9 : ZMod p)) := by
  have sp := (dvd_pow_self p mn.ne').trans sk
  exact Nat.dvd_antisymm
    ((rank_iff (odvd ho ((rank_iff ho).mpr sp))).mpr (exact_lift hp op ho cp mn sk))
    (rank_trans ho sk (dvd_pow_self p mn.ne'))

-- Here r is what remains after the whole p-part has been removed.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem tail_size {r d u : ℕ} (ho : Odd u) (su : u ∣ 9^u+1)
    (sr : r ∣ 9^u+1) (orr : Odd r) (hr : 1 < r) (f : ¬5 ∣ r)
    (du : d ∣ u) (h : 4*d ∣ r-1) (lo : 505 ≤ d) :
    62500 < r ∧ (r.Prime ∨ 25000000 < r) := by
  by_cases b : r ≤ 25000000
  · have factors (t : ℕ) (ht : t.Prime) (tr : t ∣ r) : t ∈ ([5, 101, 1181, 3001, 8501, 62501, 170021, 212501, 394201, 1020101, 1151401, 1224121,
          1250021, 2007701, 4250021, 9375001, 10937501, 17256773, 20402021, 20402521] : List ℕ) :=
      support_pool ho su ht (odvd orr tr) (tr.trans sr)
        ((Nat.le_of_dvd (by omega : 0 < r) tr).trans b)
    have rm := in_ranks (by omega : r ≠ 0) b factors
    have bd := Nat.le_of_dvd (show 0 < r-1 by omega) h
    have dm : d ∈ ([1, 5, 25, 101, 125, 505, 625, 1181, 2525, 3001, 3125, 5905, 8501, 10201, 12625, 15005,
          15625, 29525, 42505, 51005, 62501, 63125, 75025, 78125, 119281, 147625, 170021, 212501,
          212525, 255025, 303101, 312505, 315625, 375125, 390625, 394201, 596405, 738125, 850105,
          858601, 1020101, 1030301, 1062505, 1062625, 1151401, 1224121, 1250021, 1275125, 1394761,
          1515505, 1562525, 1578125, 1875625, 1953125, 1971005, 2007701, 2982025, 3544181,
          3690625, 4250021, 4250525, 4293005, 5100505, 5151505, 5312525, 5313125, 5757005,
          6120605, 6250105, 6312601, 6375625, 6973805, 7577525, 7812625, 7890625, 9006001,
          9375001, 9378125, 9765625, 9855025, 10038505, 10039681, 10937501, 12047381, 14910125,
          17172121, 17256773, 17720905, 18453125, 20402021, 20402521, 21250105, 21252625,
          21462601, 21465025] : List ℕ) := by
      refine in_ranks (by omega) (by omega) ?_
      intro t ht td
      have := Nat.le_of_dvd (show 0 < d by omega) td
      have tu := td.trans du
      exact support_pool ho su ht (odvd ho tu) (tu.trans su) (by omega)
    have test : ∀ a ∈ ([1, 5, 25, 101, 125, 505, 625, 1181, 2525, 3001, 3125, 5905, 8501, 10201, 12625, 15005,
          15625, 29525, 42505, 51005, 62501, 63125, 75025, 78125, 119281, 147625, 170021, 212501,
          212525, 255025, 303101, 312505, 315625, 375125, 390625, 394201, 596405, 738125, 850105,
          858601, 1020101, 1030301, 1062505, 1062625, 1151401, 1224121, 1250021, 1275125, 1394761,
          1515505, 1562525, 1578125, 1875625, 1953125, 1971005, 2007701, 2982025, 3544181,
          3690625, 4250021, 4250525, 4293005, 5100505, 5151505, 5312525, 5313125, 5757005,
          6120605, 6250105, 6312601, 6375625, 6973805, 7577525, 7812625, 7890625, 9006001,
          9375001, 9378125, 9765625, 9855025, 10038505, 10039681, 10937501, 12047381, 14910125,
          17172121, 17256773, 17720905, 18453125, 20402021, 20402521, 21250105, 21252625,
          21462601, 21465025] : List ℕ), 1 < a → ¬5 ∣ a → ∀ i ∈ ([1, 5, 25, 101, 125, 505, 625, 1181, 2525, 3001, 3125, 5905, 8501, 10201, 12625, 15005,
          15625, 29525, 42505, 51005, 62501, 63125, 75025, 78125, 119281, 147625, 170021, 212501,
          212525, 255025, 303101, 312505, 315625, 375125, 390625, 394201, 596405, 738125, 850105,
          858601, 1020101, 1030301, 1062505, 1062625, 1151401, 1224121, 1250021, 1275125, 1394761,
          1515505, 1562525, 1578125, 1875625, 1953125, 1971005, 2007701, 2982025, 3544181,
          3690625, 4250021, 4250525, 4293005, 5100505, 5151505, 5312525, 5313125, 5757005,
          6120605, 6250105, 6312601, 6375625, 6973805, 7577525, 7812625, 7890625, 9006001,
          9375001, 9378125, 9765625, 9855025, 10038505, 10039681, 10937501, 12047381, 14910125,
          17172121, 17256773, 17720905, 18453125, 20402021, 20402521, 21250105, 21252625,
          21462601, 21465025] : List ℕ), 505 ≤ i →
        4*i ∣ a-1 → 62500 < a ∧ a ∈ ([5, 101, 1181, 3001, 8501, 62501, 170021, 212501, 394201, 1020101, 1151401, 1224121,
          1250021, 2007701, 4250021, 9375001, 10937501, 17256773, 20402021, 20402521] : List ℕ) := by decide +kernel
    have cert : ∀ a ∈ ([5, 101, 1181, 3001, 8501, 62501, 170021, 212501, 394201, 1020101, 1151401, 1224121,
          1250021, 2007701, 4250021, 9375001, 10937501, 17256773, 20402021, 20402521] : List ℕ), ∀ t ∈ ([5, 101, 1181, 3001, 8501, 62501, 170021, 212501, 394201, 1020101, 1151401, 1224121,
          1250021, 2007701, 4250021, 9375001, 10937501, 17256773, 20402021, 20402521] : List ℕ), t ∣ a → t=a := by decide +kernel
    obtain ⟨lt,cm⟩ := test _ rm hr f _ dm lo h
    have hp := Nat.minFac_prime (by omega : r ≠ 1)
    have dv := Nat.minFac_dvd r
    have eq := cert _ cm _ (factors _ hp dv) dv
    rw [eq] at hp
    exact ⟨lt,Or.inl hp⟩
  · exact ⟨by omega,Or.inr (by omega)⟩

theorem gap_order {u D d r : ℕ} (ho : Odd u) (su : u ∣ 9^u+1)
    (Du : D ∣ u) (dD : d ∣ D) (dr : 4*d ∣ r-1) (neg : ¬ D ∣ r-1) :
    5*d ≤ D := by
  obtain ⟨a,ha⟩ := dD
  have au : a ∣ u := (show a ∣ D by rw [ha]; exact Nat.dvd_mul_left _ _).trans Du
  have hc := divisor_class (odvd ho au) ho (au.trans su)
  have ne : a ≠ 1 := by
    intro h
    rw [h,mul_one] at ha
    rw [ha] at neg
    exact neg ((Nat.dvd_mul_left _ _).trans dr)
  rw [ha,mul_comm 5]
  exact Nat.mul_le_mul_left _ (by omega)

theorem large_loss {p m r D s : ℕ} (hp : p.Prime) (h : 2 ≤ m) (hr : 1 < r)
    (hD : 0 < D) (e : p^m*r=4*(D*s)+1)
    (div : 64*D ∣ (p-1)*r.totient) :
    16*(p+1)*p^(m-2) < s := by
  have lp := hp.two_le
  have phi := Nat.totient_pos.mpr (show 0 < r by omega)
  have bd := Nat.le_of_dvd (Nat.mul_pos (show 0 < p-1 by omega) phi) div
  have aux := Nat.mul_le_mul_right ((p+1)*p^(m-2)) bd
  have eq : (p-1)*(p+1)+1=p^2 := by
    have := Nat.sub_add_cancel (by omega : 1 ≤ p)
    nlinarith
  have part : (p-1)*(p+1)*p^(m-2)+p^(m-2)=p^m := by
    rw [← add_one_mul,eq,← pow_add,Nat.add_sub_of_le h]
  have lt := Nat.mul_le_mul_left (p^m) (Nat.totient_lt r hr)
  have le := Nat.mul_le_mul_right r.totient
    (show (p-1)*(p+1)*p^(m-2) ≤ p^m by omega)
  have sp := pow_pos hp.pos m
  have sp2 : 2 ≤ p^m := lp.trans (Nat.le_self_pow (by omega) p)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*D by omega)
  nlinarith only [lt,le,e,aux,sp2]

-- Write the two factors as 4Da+1 and 4Db+1. Modulo 24 one
-- is 1 and the other 5, hence 6 divides ab. Then s ≡ a+b.
theorem pair_plus {x y D s : ℕ} (ho : Odd (D*s)) (su : D*s ∣ 9^(D*s)+1)
    (e : x*y = 4*(D*s)+1) (hc : D*s%3=1)
    (sk : x*y ∣ 9^(D*s)+1) (xx : 1 < x) (yy : 1 < y)
    (xd : 4*D ∣ x-1) (yd : 4*D ∣ y-1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x=4*D*a+1 ∧ y=4*D*b+1 ∧
    s=4*D*a*b+a+b ∧ 25 ≤ a+b ∧ 24 ≤ a*b ∧ (6 ∣ a ∨ 6 ∣ b) ∧ 96*D+25 ≤ s := by
  obtain ⟨a,ha⟩ := xd
  obtain ⟨b,hb⟩ := yd
  have ex : x=4*D*a+1 := by omega
  have ey : y=4*D*b+1 := by omega
  have ap : 0 < a := by by_contra! h; rw [show a=0 by omega,mul_zero] at ha; omega
  have bp : 0 < b := by by_contra! h; rw [show b=0 by omega,mul_zero] at hb; omega
  have dD := Nat.dvd_mul_right D s
  have sp := Nat.dvd_mul_left s D
  have dp := pos_factor dD (by omega)
  have ds := divisor_class (odvd ho dD) ho (dD.trans su)
  have cs := divisor_class (odvd ho sp) ho (sp.trans su)
  have su24 := divisor_class ho ho su
  have mult : s=4*D*a*b+a+b := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4*D)
    have he : 4*D*(4*D*a*b+a+b)+1=x*y := by rw [ex,ey]; ring
    rw [e,← mul_assoc] at he
    omega
  have o : Odd (x*y) := Nat.odd_iff.mpr (by omega)
  have xd' := Nat.dvd_mul_right x y
  have yd' := Nat.dvd_mul_left y x
  have cx := divisor_class (odvd o xd') ho (xd'.trans sk)
  have cy := divisor_class (odvd o yd') ho (yd'.trans sk)
  have sep : 6 ∣ a ∨ 6 ∣ b := by
    have co : Nat.Coprime 6 D := by
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec]
      rcases ds with h|h
      · rw [show D%6=1 by omega]; decide
      · rw [show D%6=5 by omega]; decide
    have v : x%24=1 ∨ y%24=1 := by
      have t : x*y%24=5 := by omega
      by_contra! h
      rw [Nat.mul_mod,cx.resolve_left h.1,cy.resolve_left h.2] at t
      omega
    rcases v with v|v
    · rw [ex,mul_assoc] at v
      exact Or.inl (co.dvd_of_dvd_mul_left (show 6 ∣ D*a by omega))
    · rw [ey,mul_assoc] at v
      exact Or.inr (co.dvd_of_dvd_mul_left (show 6 ∣ D*b by omega))
  have h6 : 6 ∣ a*b := sep.elim (fun h => dvd_mul_of_dvd_left h b) (fun h => dvd_mul_of_dvd_right h a)
  have m6 : 6 ≤ a*b := Nat.le_of_dvd (Nat.mul_pos ap bp) h6
  have sum : 25 ≤ a+b := by
    have ub : 24 ∣ 4*D*a*b := by
      rw [mul_assoc (4*D), mul_assoc 4]
      exact Nat.mul_dvd_mul (dvd_refl 4) (dvd_mul_of_dvd_right h6 D)
    by_contra! bad
    have ff : a+b ≤ 5 := by omega
    have le : a ≤ 4 := by omega
    interval_cases a <;> omega
  have prod : 24 ≤ a*b := by
    have := Nat.zero_le ((a-1)*(b-1))
    have ha1 : a-1+1=a := by omega
    have hb1 : b-1+1=b := by omega
    have he : (a-1)*(b-1)+a+b=a*b+1 := by
      nlinarith only [congrArg (fun n => n*(b-1)) ha1,congrArg (fun n => a*n) hb1, hb1]
    omega
  refine ⟨a,b,ap,bp,ex,ey,mult,sum,prod,sep,?_⟩
  have := Nat.mul_le_mul_left (4*D) prod
  nlinarith only [sum,mult,this]

/-! Prime powers in the quotient s when both factors are 1 modulo 4D -/

theorem five_remainder (j m n : ℕ) (h : 5^n ≡ 1 [MOD m]) :
    5^j % m = 5^(j%n) % m := by
  have t := (h.pow (j/n)).mul_left (5^(j%n))
  rw [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at t
  exact t

-- Only one small sum of the parameters survives when s is a prime power.
-- The possibilities 24, 114, 126 force 13 or 31 into the index.
-- Both primes were excluded in the first residue calculation.
theorem twenty_five {D j w : ℕ} (dj : D%24=1) (n13 : ¬13 ∣ D) (n31 : ¬31 ∣ D)
    (ws : w=24 ∨ w=114 ∨ w=126 ∨ w=156) (h : 5^j=4*D*w+25) :
    w=156 ∧ j%96=6 := by
  rcases ws with rfl|rfl|rfl|rfl
  · have z : ∀ i : Fin 8, (5^i.val%1248)%96=25 → 5^i.val%1248=25 := by decide +kernel
    have hh := five_remainder j 1248 8 (by decide)
    have hi := z ⟨j%8,by omega⟩
    dsimp only at hi
    omega
  · have z : ∀ i : Fin 18, (5^i.val%14136)%456=25 → 5^i.val%14136=25 := by decide +kernel
    have hh := five_remainder j 14136 18 (by decide)
    have hi := z ⟨j%18,by omega⟩
    dsimp only at hi
    omega
  · have z : ∀ i : Fin 6, (5^i.val%15624)%504=25 → 5^i.val%15624=25 := by decide +kernel
    have hh := five_remainder j 15624 6 (by decide)
    have hi := z ⟨j%6,by omega⟩
    dsimp only at hi
    omega
  · have z : ∀ i : Fin 96, 5^i.val%14976=649 → i.val=6 := by decide +kernel
    have hh := five_remainder j 14976 96 (by decide)
    exact ⟨rfl,z ⟨j%96,by omega⟩ (by dsimp only; omega)⟩

theorem twenty_nine {D j w : ℕ} (ws : w=120 ∨ w=138 ∨ w=198 ∨ w=204)
    (h : 5^j=4*D*w+29) : False := by
  rcases ws with rfl|rfl|rfl|rfl
  · have jn : j ≠ 0 := by rintro rfl; rw [pow_zero] at h; omega
    have := dvd_pow_self 5 jn
    omega
  · have z : ∀ i : Fin 22, 5^i.val%552 ≠ 29 := by decide +kernel
    have hh := five_remainder j 552 22 (by decide)
    exact z ⟨j%22,by omega⟩ (by dsimp only; omega)
  · have z : ∀ i : Fin 30, 5^i.val%792 ≠ 29 := by decide +kernel
    have hh := five_remainder j 792 30 (by decide)
    exact z ⟨j%30,by omega⟩ (by dsimp only; omega)
  · have z : ∀ i : Fin 16, 5^i.val%816 ≠ 29 := by decide +kernel
    have hh := five_remainder j 816 16 (by decide)
    exact z ⟨j%16,by omega⟩ (by dsimp only; omega)

-- In the remaining case the two factors are 37 and 40 modulo 97.
-- Neither is a square or a cube modulo 97.
theorem missing_small_factors {p m j : ℕ} (p2 : 2 ≤ m)
    (h : j%96=6) (e : (5^j=13*p^m+12 ∨ 5^j=12*p^m+13)) :
    5 ≤ m ∧ ¬2 ∣ m ∧ ¬3 ∣ m := by
  have v := five_remainder j 97 96 (by decide)
  rw [h] at v
  have u : 5^j%97=8 := by omega
  have bad (y : ℕ) (a : y%97=37 ∨ y%97=40) (d : ℕ) (hd : d=2 ∨ d=3)
      (eq : p^m=y) (dv : d ∣ m) : False := by
    obtain ⟨i,hi⟩ := dv
    rw [←eq,hi,mul_comm,pow_mul,Nat.pow_mod] at a
    have chk : ∀ x : Fin 97, ∀ c ∈ ([2,3] : List ℕ), x.val^c%97=37 ∨ x.val^c%97=40 → False := by
      decide +kernel
    exact chk ⟨p^i%97,by omega⟩ _ (by simp;exact hd) a
  have aa : p^m%97=37 ∨ p^m%97=40 := by omega
  have two : ¬2 ∣ m := bad _ aa 2 (Or.inl rfl) rfl
  have three : ¬3 ∣ m := bad _ aa 3 (Or.inr rfl) rfl
  exact ⟨by omega,two,three⟩

theorem leftover {D s a b t j R : ℕ} (ho : Odd (D*s)) (su : D*s ∣ 9^(D*s)+1)
    (sab : s=4*D*a*b+a+b) (ht : t.Prime) (jp : 0 < j) (eq : s=t^j*R) :
    R*(a+b) ≡ R^2 [MOD 4*orderOf (-(9 : ZMod t))] := by
  have ts : t ∣ s := by rw [eq];exact dvd_mul_of_dvd_left (dvd_pow_self t jp.ne') _
  have tu := ts.trans (Nat.dvd_mul_left _ D)
  have dt := tu.trans su
  have dp := prime_rank ht (odvd ho tu) ho dt
  have rt : (orderOf (-(9 : ZMod t))).Coprime t := by
    apply (ht.coprime_iff_not_dvd.mpr _).symm
    intro h
    have := ht.two_le
    have := Nat.le_of_dvd (show 0 < t-1 by omega) (h.trans ((Nat.dvd_mul_left _ _).trans dp))
    omega
  have dr : orderOf (-(9 : ZMod t)) ∣ D*R := by
    have h := (rank_iff ho).mpr dt
    rw [eq,mul_left_comm] at h
    exact (rt.pow_right j).dvd_of_dvd_mul_left h
  have le : R*(a+b) ≤ R*s := Nat.mul_le_mul_left _ (by omega)
  have modr : R*(a+b) ≡ R*s [MOD 4*orderOf (-(9 : ZMod t))] := by
    apply (Nat.modEq_iff_dvd' le).mpr
    have e : R*s=4*(D*R)*(a*b)+R*(a+b) := by rw [sab];ring
    rw [e,Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left 4 dr) _
  have ht1 : 1 ≡ t [MOD 4*orderOf (-(9 : ZMod t))] := (Nat.modEq_iff_dvd' ht.pos).mpr dp
  have h := ((ht1.pow j).mul_right R).mul_left R
  rw [one_pow,one_mul,← sq,← eq] at h
  exact modr.trans h.symm

set_option maxHeartbeats 1200000 in
theorem small_pair {p m a b D s t j : ℕ} (mn : 2 ≤ m) (ho : Odd (D*s))
    (su : D*s ∣ 9^(D*s)+1) (uc : D*s%120=25)
    (ap : 0 < a) (bp : 0 < b) (px : p^m=4*D*a+1)
    (sab : s=4*D*a*b+a+b) (sm : 25 ≤ a+b) (sep : 6 ∣ a ∨ 6 ∣ b)
    (ht : t.Prime) (eq : s=t^j) (low : a+b < 49) :
    a+b=25 ∧ a*b=156 ∧ t=5 ∧ j%96=6 ∧ 5 ≤ m ∧ ¬2 ∣ m ∧ ¬3 ∣ m := by
  have jp : 0 < j := by by_contra! h;rw [show j=0 by omega,pow_zero] at eq;omega
  have h6 : 6 ∣ a*b := sep.elim (fun h => dvd_mul_of_dvd_left h b) (fun h => dvd_mul_of_dvd_right h a)
  have h24 : 24 ∣ 4*D*a*b := by
    rw [mul_assoc (4*D),mul_assoc 4]
    exact Nat.mul_dvd_mul (dvd_refl 4) (dvd_mul_of_dvd_right h6 D)
  have sd := Nat.dvd_mul_left s D
  have cls := divisor_class (odvd ho sd) ho (sd.trans su)
  have sum : a+b=25 ∨ a+b=29 := by omega
  have tu := (show t ∣ s by rw [eq]; exact dvd_pow_self _ jp.ne').trans sd
  have de : orderOf (-(9 : ZMod t))=1 := by
    have hr := leftover ho su sab ht jp (show s=t^j*1 by rw [mul_one];exact eq)
    rw [one_mul,one_pow] at hr
    have d := (Nat.modEq_iff_dvd' (by omega : 1 ≤ a+b)).mp hr.symm
    have du := (rank_iff ho).mpr (tu.trans su)
    have dc := divisor_class (odvd ho du) ho (du.trans su)
    have := Nat.le_of_dvd (by omega : 0 < a+b-1) d
    by_contra ne
    rw [show orderOf (-(9 : ZMod t))=5 by omega] at d
    omega
  have ft : t=5 := by
    have v := rank_shorten ho (tu.trans su)
    rw [de] at v
    have small := Nat.le_of_dvd (by decide : 0 < 9^1+1) v
    have := small_support ho su ht (odvd ho tu) (tu.trans su) (by omega)
    omega
  rw [ft] at eq
  have ee : 5^j=4*D*(a*b)+(a+b) := by rw [← eq,sab];ring
  have no (q : ℕ) (hq : q%24 ≠ 1) (hq' : q%24 ≠ 5) : ¬q ∣ D := by
    intro h
    have d := h.trans (Nat.dvd_mul_right D s)
    exact (divisor_class (odvd ho d) ho (d.trans su)).elim hq hq'
  have table : ∀ x y : Fin 30, 0 < x.val → 0 < y.val → (6 ∣ x.val ∨ 6 ∣ y.val) →
      (x.val+y.val=25 → x.val*y.val=24 ∨ x.val*y.val=114 ∨ x.val*y.val=126 ∨ x.val*y.val=156) ∧
      (x.val+y.val=29 → x.val*y.val=120 ∨ x.val*y.val=138 ∨ x.val*y.val=198 ∨ x.val*y.val=204) :=
    by decide +kernel
  have ch := table ⟨a,by omega⟩ ⟨b,by omega⟩ ap bp sep
  rcases sum with sum|sum
  · have dj : D%24=1 := by
      have v : D*s%24=1 := by omega
      rw [Nat.mul_mod,show s%24=1 by omega,mul_one,Nat.mod_mod] at v
      exact v
    rw [sum] at ee
    obtain ⟨w,j6⟩ := twenty_five dj (no 13 (by decide) (by decide))
      (no 31 (by decide) (by decide)) (ch.1 sum) ee
    refine ⟨sum,w,ft,j6,missing_small_factors (p := p) mn j6 ?_⟩
    have tab : ∀ i : Fin 25, i.val*(25-i.val)=156 → i.val=12 ∨ i.val=13 := by decide +kernel
    have aa : a=12 ∨ a=13 :=
      tab ⟨a,by omega⟩ (show a*(25-a)=156 by rwa [show 25-a=b by omega])
    change a*b=156 at w
    rw [w] at ee
    rcases aa with h|h <;> rw [h] at px <;> omega
  · rw [sum] at ee
    exact (twenty_nine (ch.2 sum) ee).elim

/-! A lower bound from the residues of coprime factors -/

-- Each table pairs a residue modulo 96 with a lower bound for phi(n)/R(n).
-- The three domains are primes, numbers >1 and composite numbers.

theorem cost_prime {p u : ℕ} (hp : p.Prime) (op : Odd p)
    (ho : Odd u) (su : u ∣ 9^u+1) (sp : p ∣ 9^u+1) :
    ∃ a, (p%96,a) ∈ ([(1,96),(5,4),(25,24),(29,28),(49,48),(53,52),(73,72),(77,76)] : List (ℕ × ℕ)) ∧ a*orderOf (-(9 : ZMod p)) ≤ p-1 := by
  have hp2 := hp.two_le
  have du := (rank_iff ho).mpr sp
  have dp := divisor_class (odvd ho du) ho (du.trans su)
  obtain ⟨t,ht⟩ := prime_rank hp op ho sp
  have tp : 0 < t := by by_contra! nt; rw [show t=0 by omega,mul_zero] at ht; omega
  let b := if t%24=0 then 24 else t%24
  have hb : b ≤ t := by dsimp [b]; split <;> omega
  have e : p%96=(4*(orderOf (-(9 : ZMod p))%24)*(t%24)+1)%96 := by
    have r1 : 4*orderOf (-(9 : ZMod p)) ≡ 4*(orderOf (-(9 : ZMod p))%24) [MOD 96] :=
      ((Nat.mod_modEq (orderOf (-(9 : ZMod p))) 24).symm.mul_left' 4)
    have r2 : 4*(orderOf (-(9 : ZMod p))%24)*t ≡ 4*(orderOf (-(9 : ZMod p))%24)*(t%24) [MOD 96] := by
      rw [mul_right_comm, mul_right_comm 4 _ (t%24)]
      exact ((Nat.mod_modEq t 24).symm.mul_left' 4).mul_right _
    have g := ((r1.mul_right t).trans r2).add_right 1
    rw [← ht, Nat.sub_add_cancel (by omega : 1 ≤ p)] at g
    exact g
  have chk : ∀ i : Fin 24, ∀ z ∈ ([1,5] : List ℕ),
      let v := (4*z*i.val+1)%96
      (v%24=1 ∨ v%24=5) → (([(1,96),(5,4),(25,24),(29,28),(49,48),(53,52),(73,72),(77,76)] : List (ℕ × ℕ)).any fun w =>
        decide (w.1=v ∧ w.2≤4*(if i.val=0 then 24 else i.val)))=true := by decide +kernel
  have cl : p%96%24=1 ∨ p%96%24=5 := by have := divisor_class op ho sp; omega
  rw [e] at cl
  have hz : orderOf (-(9 : ZMod p))%24 ∈ ([1,5] : List ℕ) := by simp; exact dp
  obtain ⟨w,mw,vw⟩ := List.any_eq_true.mp (chk ⟨t%24,by omega⟩ _ hz cl)
  obtain ⟨h1,h2⟩ := of_decide_eq_true vw
  have eq : w.1=p%96 := h1.trans e.symm
  refine ⟨w.2,by rw [←eq];exact mw,?_⟩
  have hle : w.2 ≤ 4*t := le_trans (show w.2 ≤ 4*b from h2) (Nat.mul_le_mul_left 4 hb)
  rw [ht,mul_right_comm 4]
  exact Nat.mul_le_mul_right _ hle

theorem rank_pair {u x y : ℕ} (ho : Odd u) (co : x.Coprime y) (h : x*y ∣ 9^u+1) :
    orderOf (-(9 : ZMod (x*y))) ∣ orderOf (-(9 : ZMod x)) * orderOf (-(9 : ZMod y)) := by
  have ox := odvd ho ((rank_iff ho).mpr ((Nat.dvd_mul_right x y).trans h))
  have oy := odvd ho ((rank_iff ho).mpr ((Nat.dvd_mul_left y x).trans h))
  have om := ox.mul oy
  exact (rank_iff om).mpr (co.mul_dvd_of_dvd_of_dvd
    ((rank_iff om).mp (Nat.dvd_mul_right _ _)) ((rank_iff om).mp (Nat.dvd_mul_left _ _)))

theorem cost_repeated {u n q : ℕ} (ho : Odd u) (su : u ∣ 9^u+1)
    (on' : Odd n) (sn : n ∣ 9^u+1) (cn : u.Coprime n) (n5 : ¬5 ∣ n)
    (hq : q.Prime) (sq : q^2 ∣ n) :
    ∃ c, (n%96,c) ∈ ([(1,304),(5,384),(25,16),(29,64),(49,112),(53,192),(73,208),(77,288)] : List (ℕ × ℕ)) ∧ c*orderOf (-(9 : ZMod n)) ≤ n.totient := by
  have qn := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans sq
  have oq := odvd on' qn
  have qr := qn.trans sn
  have big : 101 ≤ q := by
    by_contra! small
    have := small_support ho su hq oq qr (by omega)
    exact n5 (by rw [show 5=q by omega]; exact qn)
  have vf := prime_four hq oq qr
  have four : 4*q ∣ n.totient := by
    apply Dvd.dvd.trans _ (Nat.totient_dvd_of_dvd sq)
    rw [Nat.totient_prime_pow_succ hq 1, pow_one, mul_comm 4]
    exact Nat.mul_dvd_mul_left q vf
  have dm := (rank_iff ho).mpr sn
  have cop : Nat.Coprime (4*q) (orderOf (-(9 : ZMod n))) :=
    (coprime_four (odvd ho dm)).mul_left ((cn.of_dvd_right qn).of_dvd_left dm).symm
  have pos := Nat.totient_pos.mpr (Odd.pos on')
  have obj := Nat.le_of_dvd pos (cop.mul_dvd_of_dvd_of_dvd four (rank_phi ho sn))
  have table : ∀ i : Fin 96, i.val%24=1 ∨ i.val%24=5 →
      (([(1,304),(5,384),(25,16),(29,64),(49,112),(53,192),(73,208),(77,288)] : List (ℕ × ℕ)).any fun w => decide (w.1=i.val ∧ w.2 ≤ 404))=true := by decide +kernel
  have hc := divisor_class on' ho sn
  obtain ⟨w,hw,hh⟩ := List.any_eq_true.mp (table ⟨n%96,by omega⟩ (by dsimp; omega))
  obtain ⟨ee,be⟩ := of_decide_eq_true hh
  have en : w.1=n%96 := ee
  exact ⟨w.2,by rw [← en]; exact hw,
    (Nat.mul_le_mul_right _ (show w.2 ≤ 4*q by omega)).trans obj⟩

-- A prime times a coprime nontrivial factor. The orders are
-- submultiplicative, so the lower bounds multiply.
theorem join_cost {q t : ℕ} (hq : q.Prime) (co : q.Coprime t)
    (ho : Odd (orderOf (-(9 : ZMod q)))) (ot : Odd (orderOf (-(9 : ZMod t))))
    (rank : orderOf (-(9 : ZMod (q*t))) ∣ orderOf (-(9 : ZMod q)) * orderOf (-(9 : ZMod t)))
    (cq : ∃ a, (q%96,a) ∈ ([(1,96),(5,4),(25,24),(29,28),(49,48),(53,52),(73,72),(77,76)] : List (ℕ × ℕ)) ∧ a*orderOf (-(9 : ZMod q)) ≤ q-1)
    (ct : (∃ b, (t%96,b) ∈ ([(1,96),(5,4),(25,24),(29,28),(49,48),(53,52),(73,72),(77,76)] : List (ℕ × ℕ)) ∧ b*orderOf (-(9 : ZMod t)) ≤ t-1 ∧ t.Prime) ∨
      (∃ b, (t%96,b) ∈ ([(1,304),(5,384),(25,16),(29,64),(49,112),(53,192),(73,208),(77,288)] : List (ℕ × ℕ)) ∧ b*orderOf (-(9 : ZMod t)) ≤ t.totient)) :
    ∃ c, ((q*t)%96,c) ∈ ([(1,304),(5,384),(25,16),(29,64),(49,112),(53,192),(73,208),(77,288)] : List (ℕ × ℕ)) ∧ c*orderOf (-(9 : ZMod (q*t))) ≤ (q*t).totient := by
  obtain ⟨a,ha,la⟩ := cq
  have bt : ∃ b, (t%96,b) ∈ ([(1,96),(5,4),(25,16),(29,28),(49,48),(53,52),(73,72),(77,76)] : List (ℕ × ℕ)) ∧ b*orderOf (-(9 : ZMod t)) ≤ t.totient := by
    have table : ∀ v ∈ ([(1,96),(5,4),(25,24),(29,28),(49,48),(53,52),(73,72),(77,76)] : List (ℕ × ℕ)) ++ ([(1,304),(5,384),(25,16),(29,64),(49,112),(53,192),(73,208),(77,288)] : List (ℕ × ℕ)),
        (([(1,96),(5,4),(25,16),(29,28),(49,48),(53,52),(73,72),(77,76)] : List (ℕ × ℕ)).any fun w => decide (w.1=v.1 ∧ w.2 ≤ v.2)) = true := by decide +kernel
    have both : ∃ b, (t%96,b) ∈ ([(1,96),(5,4),(25,24),(29,28),(49,48),(53,52),(73,72),(77,76)] : List (ℕ × ℕ)) ++ ([(1,304),(5,384),(25,16),(29,64),(49,112),(53,192),(73,208),(77,288)] : List (ℕ × ℕ)) ∧ b*orderOf (-(9 : ZMod t)) ≤ t.totient := by
      rcases ct with ⟨b,h,l,hp⟩|⟨b,h,l⟩
      · exact ⟨b,List.mem_append.mpr (Or.inl h),by rw [Nat.totient_prime hp]; exact l⟩
      · exact ⟨b,List.mem_append.mpr (Or.inr h),l⟩
    obtain ⟨b,h,l⟩ := both
    obtain ⟨w,hw,he⟩ := List.any_eq_true.mp (table _ h)
    obtain ⟨hh,hl⟩ := of_decide_eq_true he
    have eq : w.1=t%96 := hh
    exact ⟨w.2,by rw [←eq];exact hw,(Nat.mul_le_mul_right _ hl).trans l⟩
  obtain ⟨b,hb,lb⟩ := bt
  have conv : ∀ v ∈ ([(1,96),(5,4),(25,24),(29,28),(49,48),(53,52),(73,72),(77,76)] : List (ℕ × ℕ)), ∀ z ∈ ([(1,96),(5,4),(25,16),(29,28),(49,48),(53,52),(73,72),(77,76)] : List (ℕ × ℕ)),
      (([(1,304),(5,384),(25,16),(29,64),(49,112),(53,192),(73,208),(77,288)] : List (ℕ × ℕ)).any fun w => decide (w.1=v.1*z.1%96 ∧ w.2 ≤ v.2*z.2))=true := by
    decide +kernel
  obtain ⟨w,hw,he⟩ := List.any_eq_true.mp (conv _ ha _ hb)
  obtain ⟨heq,hb'⟩ := of_decide_eq_true he
  have hw1 : w.1=q%96*(t%96)%96 := heq
  have hw2 : w.2 ≤ a*b := hb'
  refine ⟨w.2,by rw [Nat.mul_mod,←hw1]; exact hw,?_⟩
  rw [Nat.totient_mul co,Nat.totient_prime hq]
  have rr := Nat.le_of_dvd (Nat.mul_pos (Odd.pos ho) (Odd.pos ot)) rank
  apply le_trans (Nat.mul_le_mul hw2 rr)
  rw [mul_mul_mul_comm]
  exact Nat.mul_le_mul la lb

theorem cost_composite {u n : ℕ} (ho : Odd u) (su : u ∣ 9^u+1)
    (on' : Odd n) (sn : n ∣ 9^u+1) (cn : u.Coprime n) (n5 : ¬5 ∣ n)
    (hn : 1 < n) (np : ¬n.Prime) :
    ∃ c, (n%96,c) ∈ ([(1,304),(5,384),(25,16),(29,64),(49,112),(53,192),(73,208),(77,288)] : List (ℕ × ℕ)) ∧ c*orderOf (-(9 : ZMod n)) ≤ n.totient := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let q := n.minFac
    have hq : q.Prime := Nat.minFac_prime (show n ≠ 1 by omega)
    have qn : q ∣ n := Nat.minFac_dvd _
    obtain ⟨t,et⟩ := qn
    have qn : q ∣ n := Nat.minFac_dvd _
    by_cases h : q ∣ t
    · have sq : q^2 ∣ n := by rw [et,pow_two];exact Nat.mul_dvd_mul_left q h
      exact cost_repeated ho su on' sn cn n5 hq sq
    have tn : t ∣ n := by rw [et];exact Nat.dvd_mul_left _ _
    have tp := pos_factor tn (by omega)
    have ht : 1 < t := by
      by_contra! le
      rw [show t=1 by omega,mul_one] at et
      exact np (et.symm ▸ hq)
    have lt : t < n := by
      have := Nat.mul_le_mul_right t hq.two_le
      omega
    have co := hq.coprime_iff_not_dvd.mpr h
    have oq := odvd on' qn
    have ot := odvd on' tn
    have sq := qn.trans sn
    have st := tn.trans sn
    have g := rank_pair ho co (show q*t ∣ 9^u+1 by rw [← et]; exact sn)
    rw [et]
    refine join_cost hq co (odvd ho ((rank_iff ho).mpr sq)) (odvd ho ((rank_iff ho).mpr st))
      g (cost_prime hq oq ho su sq) ?_
    by_cases pt : t.Prime
    · obtain ⟨b,hb,lb⟩ := cost_prime pt ot ho su st
      exact Or.inl ⟨b,hb,lb,pt⟩
    · exact Or.inr (ih t lt ot st (cn.of_dvd_right tn) (fun h5 => n5 (h5.trans tn)) ht pt)

theorem compare_pair {p r D s K : ℕ} (hp : p.Prime) (hr : 1 < r)
    (e : p^2*r=4*(D*s)+1) (bd : K*D ≤ (p-1)*r.totient) :
    K*(p+1) < 4*s := by
  have eq : (p-1)*(p+1)+1=p^2 := by
    have := Nat.sub_add_cancel (show 1 ≤ p from hp.pos)
    nlinarith
  have aux := Nat.mul_le_mul_right (p+1) bd
  have lt := Nat.mul_le_mul_left (p^2) (Nat.totient_lt r hr)
  have le := Nat.mul_le_mul_right r.totient
    (show (p-1)*(p+1) ≤ p^2 by omega)
  have sp := Nat.pow_le_pow_left hp.two_le 2
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le D)
  nlinarith only [lt,le,e,aux,sp]

theorem two_cost {p r s D : ℕ} (hp : p.Prime) (op : Odd p) (hr : 1 < r)
    (np : ¬r.Prime) (cp : p.Coprime r) (n5 : ¬5 ∣ r)
    (ho : Odd (D*s)) (su : D*s ∣ 9^(D*s)+1)
    (e : p^2*r=4*(D*s)+1) (sk : p^2*r ∣ 9^(D*s)+1)
    (uc : D*s%120=25) (de : D=orderOf (-(9 : ZMod (p^2*r)))) :
    288*(p+1) < s ∧ (448*(p+1) < s ∨
      (p%96=5 ∧ 4*orderOf (-(9 : ZMod p))=p-1 ∧ D=orderOf (-(9 : ZMod p))*orderOf (-(9 : ZMod r)))) := by
  have sp := (Nat.dvd_mul_right _ _).trans sk
  have sv := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans sp
  have sr := (Nat.dvd_mul_left _ _).trans sk
  have cu := coprime_index (show r*p^2=4*(D*s)+1 by rw [mul_comm,e])
  have pu := (coprime_index e).of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0))
  have dm := rank_pair ho (cp.pow_left 2) sk
  rw [←de,lift_rank hp op ho pu (by decide : 0 < 2) sp] at dm
  have dp := Odd.pos (odvd ho ((rank_iff ho).mpr sv))
  have rp := Odd.pos (odvd ho ((rank_iff ho).mpr sr))
  have pos := Nat.mul_pos dp rp
  obtain ⟨a,ma,la⟩ := cost_prime hp op ho su sv
  obtain ⟨b,mb,lb⟩ := cost_composite ho su (tail_odd e) sr cu n5 hr np
  have pr : ((p%96)^2 * (r%96))%96=5 := by
    have eq : (p^2*r)%96=5 := by omega
    rw [Nat.mul_mod,Nat.pow_mod] at eq
    rwa [Nat.mod_mul_mod] at eq
  have table : ∀ v ∈ ([(1,96),(5,4),(25,24),(29,28),(49,48),(53,52),(73,72),(77,76)] : List (ℕ × ℕ)), ∀ w ∈ ([(1,304),(5,384),(25,16),(29,64),(49,112),(53,192),(73,208),(77,288)] : List (ℕ × ℕ)),
      (v.1^2*w.1)%96=5 → 1152 ≤ v.2*w.2 ∧
        (1792 ≤ v.2*w.2 ∨ v.1=5 ∧ v.2=4 ∧ w.2=288) := by decide +kernel
  have chk : 1152 ≤ a*b ∧ (1792 ≤ a*b ∨ p%96=5 ∧ a=4 ∧ b=288) := table _ ma _ mb pr
  have ub : a*b*(p+1) < 4*s := by
    apply compare_pair hp hr e
    apply le_trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd pos dm))
    rw [mul_mul_mul_comm]
    exact Nat.mul_le_mul la lb
  refine ⟨by have := Nat.mul_le_mul_right (p+1) chk.1; omega,?_⟩
  by_cases h : 448*(p+1) < s
  · exact Or.inl h
  right
  rcases chk.2 with hi|⟨ep,ea,eb⟩
  · have := Nat.mul_le_mul_right (p+1) hi
    omega
  subst a b
  have gap : ¬ 2304*D ≤ (p-1)*r.totient := by
    intro hg
    have := compare_pair hp hr e hg
    omega
  refine ⟨ep,?_,?_⟩
  · obtain ⟨t,ht⟩ := prime_rank hp op ho sv
    by_contra ne
    have tw : 2 ≤ t := by
      by_contra! small
      interval_cases t <;> omega
    have le : 8*orderOf (-(9 : ZMod p)) ≤ p-1 := by
      have := Nat.mul_le_mul_left (4*orderOf (-(9 : ZMod p))) tw
      omega
    apply gap
    apply le_trans (Nat.mul_le_mul_left 2304 (Nat.le_of_dvd pos dm))
    apply le_trans _ (Nat.mul_le_mul le lb)
    apply le_of_eq
    ring
  · by_contra ne
    obtain ⟨t,ht⟩ := dm
    have tw : 2 ≤ t := by
      by_contra! small
      interval_cases t <;> omega
    have le := Nat.mul_le_mul_left D tw
    apply gap
    apply le_trans _ (Nat.mul_le_mul la lb)
    nlinarith only [le,ht]

theorem full_loss {p m r s D : ℕ} (hp : p.Prime) (op : Odd p) (hr : 1 < r)
    (np : ¬r.Prime) (cp : p.Coprime r) (n5 : ¬5 ∣ r)
    (ho : Odd (D*s)) (su : D*s ∣ 9^(D*s)+1)
    (e : p^m*r=4*(D*s)+1) (sk : p^m*r ∣ 9^(D*s)+1)
    (uc : D*s%120=25) (de : D=orderOf (-(9 : ZMod (p^m*r)))) (mn : 2 ≤ m)
    (bp : 100000000 < p) (loss : 16*(p+1)*p^(m-2) < s) :
    288*(p+1) < s ∧ (448*(p+1) < s ∨
      (m=2 ∧ p%96=5 ∧ 4*orderOf (-(9 : ZMod p))=p-1 ∧ D=orderOf (-(9 : ZMod p))*orderOf (-(9 : ZMod r)))) := by
  by_cases hm : m=2
  · subst m
    obtain ⟨b,h⟩ := two_cost hp op hr np cp n5 ho su e sk uc de
    exact ⟨b,h.imp_right (fun h => ⟨rfl,h⟩)⟩
  have hi := Nat.le_self_pow (by omega : m-2 ≠ 0) p
  have := Nat.mul_le_mul_left (16*(p+1)) (show 28 ≤ p^(m-2) by omega)
  exact ⟨by omega,Or.inl (by omega)⟩

-- Pure prime powers inherit independent restrictions from every
-- geometric sum obtained by taking a prime divisor of the exponent.
theorem extra_geo {p m u : ℕ} (bp : 100000000 < p) (mn : 2 ≤ m)
    (ho : Odd u) (su : u ∣ 9^u+1) (e : p^m=4*u+1) (sk : p^m ∣ 9^u+1)
    (uc : u%120=25) (l a t j : ℕ) (hl : l.Prime) (em : m=a*l) (ht : t.Prime) :
    let G := ∑ i ∈ Finset.range l, (p^a)^i
    (G=t^j → 8081 ≤ l ∧ 68 ≤ j ∧ 67*(l-1) < 8*j*orderOf (-(9 : ZMod t))) ∧
    (∀ R : ℕ, 0 < j → G=t^j*R → R*l ≡ R^2 [MOD orderOf (-(9 : ZMod t))]) := by
  rw [em,pow_mul] at e sk
  have ap : a ≠ 0 := by rintro rfl; rw [zero_mul] at em; omega
  have hx := lt_of_lt_of_le bp (Nat.le_self_pow ap p)
  constructor
  · exact single_power ho su hl e sk (by omega) (by omega) hx ht
  intro R jp eg
  have tg := (dvd_pow_self t jp.ne').trans (Nat.dvd_mul_right (t^j) R)
  have ge := geom_sum_mul_add (p^a-1) l
  rw [Nat.sub_add_cancel (show 1 ≤ p^a by omega), e, Nat.add_right_cancel_iff, eg] at ge
  have f : 4 ∣ p^a-1 := by have := (perfect_index ho su e sk (by omega)).1; omega
  obtain ⟨b,hb⟩ := f
  rw [hb, mul_left_comm] at ge
  have tu : t ∣ u := by
    rw [← Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) ge]
    exact dvd_mul_of_dvd_left tg _
  exact geo_loss ho su e sk (by omega) ht tu eg

/-! A negative Pell obstruction when the index is a power of five -/

theorem retreat {a x y : ℤ} (ha : 0 < a) (hx : 0 < x) (hy : 1 < y)
    (h : x^2+1=(a^2+1)*y^2) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ v < y ∧ u^2+1=(a^2+1)*v^2 ∧
      u=(2*a^2+1)*x-2*a*(a^2+1)*y ∧ v=(2*a^2+1)*y-2*a*x := by
  let u := (2*a^2+1)*x-2*a*(a^2+1)*y
  let v := (2*a^2+1)*y-2*a*x
  have he : u^2+1=(a^2+1)*v^2 := by
    dsimp [u,v]
    linear_combination h
  have hxy : a*y < x := by
    have h1 : (a*y)^2 < x^2 := by nlinarith
    by_contra! h2
    have h3 := mul_self_le_mul_self (le_of_lt hx) h2
    nlinarith
  have vlt : v < y := by
    dsimp [v]
    nlinarith only [mul_lt_mul_of_pos_left hxy ha]
  have vv : 0 < v := by
    have h0 : 0 < (2*a^2+1)*y := by positivity
    have id : ((2*a^2+1)*y)^2-(2*a*x)^2=y^2+4*a^2 := by
      linear_combination -4*a^2*h
    by_contra! hbad
    have hle : (2*a^2+1)*y ≤ 2*a*x := sub_nonpos.mp hbad
    have h2 := mul_self_le_mul_self h0.le hle
    nlinarith only [id,h2,show 0 < y^2 by positivity,sq_nonneg a]
  have vu : 0 < u := by
    by_contra! bad
    have lc : a*v ≤ -u := by
      have hsq : (a*v)^2 ≤ (-u)^2 := by nlinarith
      by_contra! lt
      have hh := mul_self_lt_mul_self (by omega : 0 ≤ -u) lt
      nlinarith only [hsq,hh]
    have id : y=2*a*u+(2*a^2+1)*v := by dsimp [u,v]; ring
    nlinarith only [id,vlt,mul_le_mul_of_nonneg_left lc ha.le]
  exact ⟨u,v,vu,vv,vlt,he,rfl,rfl⟩

theorem descend {a : ℤ} (ha : 0 < a) (P : ℤ → ℤ → Prop)
    (init : P (-a) a) (step : ∀ b c, P b c → P c ((4*a^2+2)*c-b))
    (y : ℕ) (x : ℤ) (hy : 0 < y) (hx : 0 < x) (h : x^2+1=(a^2+1)*y^2) :
    P ((2*a^2+1)*x-2*a*(a^2+1)*y) x := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    by_cases y1 : y=1
    · subst y
      push_cast at *
      have hxa : x=a := by nlinarith
      rw [hxa, show (2*a^2+1)*a-2*a*(a^2+1)*1 = -a by ring]
      exact init
    obtain ⟨u,v,pu,pv,lt,eq,hu,hv⟩ := retreat ha hx (show 1 < (y : ℤ) by omega) h
    have hprev := ih v.toNat (by omega) u (by omega) pu (by rwa [Int.toNat_of_nonneg pv.le])
    rw [Int.toNat_of_nonneg pv.le] at hprev
    have nxt := step _ _ hprev
    rw [show (4*a^2+2)*u-((2*a^2+1)*u-2*a*(a^2+1)*v)=x by rw [hu,hv]; ring, hu] at nxt
    exact nxt

theorem orbit {a x : ℤ} {y : ℕ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y)
    (h : x^2+1=(a^2+1)*y^2)
    (T M : ℤ) (ht : T=4*a^2+2) (hm : M=T*(T+1)-1) :
    ∃ j : ℤ, (j=1 ∨ j=T+1 ∨ j=0 ∨ j=-(T+1) ∨ j= -1) ∧
      x ≡ a*j [ZMOD a*M] := by
  let N := a*M
  let B := a*(T+1)
  let P := fun b c : ℤ =>
    (b ≡ -a [ZMOD N] ∧ c ≡ a [ZMOD N]) ∨
    (b ≡ a [ZMOD N] ∧ c ≡ B [ZMOD N]) ∨
    (b ≡ B [ZMOD N] ∧ c ≡ 0 [ZMOD N]) ∨
    (b ≡ 0 [ZMOD N] ∧ c ≡ -B [ZMOD N]) ∨
    (b ≡ -B [ZMOD N] ∧ c ≡ -a [ZMOD N])
  have base : P (-a) a := Or.inl ⟨Int.ModEq.refl _,Int.ModEq.refl _⟩
  have step : ∀ b c : ℤ, P b c → P c ((4*a^2+2)*c-b) := by
    intro b c hbc
    rw [← ht]
    have r : T*B-a ≡ 0 [ZMOD N] := by
      apply Int.modEq_zero_iff_dvd.mpr
      exact ⟨1, by dsimp [N,B]; rw [hm]; ring⟩
    rcases hbc with ⟨hb,hc⟩|⟨hb,hc⟩|⟨hb,hc⟩|⟨hb,hc⟩|⟨hb,hc⟩
    · refine Or.inr (Or.inl ⟨hc, ?_⟩)
      have hh := (hc.mul_left T).sub hb
      rw [show T*a - -a = B by dsimp [B]; ring] at hh
      exact hh
    · exact Or.inr (Or.inr (Or.inl ⟨hc,((hc.mul_left T).sub hb).trans r⟩))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hc,?_⟩)))
      simpa using (hc.mul_left T).sub hb
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hc,?_⟩)))
      have hh := (hc.mul_left T).sub hb
      rw [show T*(-B)-0= -(T*B-a)+ -a by ring] at hh
      exact hh.trans (by simpa using r.neg.add_right (-a))
    · refine Or.inl ⟨hc,?_⟩
      have hh := (hc.mul_left T).sub hb
      rw [show T*(-a)- -B=a by dsimp [B]; ring] at hh
      exact hh
  have result := descend ha P base step y x hy hx h
  rcases result with ⟨_,hc⟩|⟨_,hc⟩|⟨_,hc⟩|⟨_,hc⟩|⟨_,hc⟩
  · exact ⟨1, by omega, by simpa using hc⟩
  · exact ⟨T+1, by omega, hc⟩
  · exact ⟨0, by omega, by simpa using hc⟩
  · exact ⟨-(T+1), by omega, by rw [mul_neg]; exact hc⟩
  · exact ⟨-1, by omega, by simpa using hc⟩

theorem pell_five {a x : ℕ} {y : ℕ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y)
    (h : x^2+1=(a^2+1)*y^2) (fa : 5 ∣ a) :
    a ∣ x ∧ (5*a ∣ x → 16*a^4 + 20*a^2 + 5 ∣ x) := by
  let T := 4*(a:ℤ)^2+2
  let M := T*(T+1)-1
  obtain ⟨j,hj,hw⟩ := orbit (a := (a:ℤ)) (x := (x:ℤ)) (y := y)
    (by exact_mod_cast ha) (by exact_mod_cast hx) hy (by exact_mod_cast h) T M rfl rfl
  have ad : (a:ℤ) ∣ (x:ℤ) := (hw.of_dvd (dvd_mul_right _ _)).dvd_iff.mpr (dvd_mul_right _ _)
  refine ⟨by exact_mod_cast ad, ?_⟩
  have hT : 5 ∣ T-2 := by
    dsimp [T]
    rw [add_sub_cancel_right]
    exact dvd_mul_of_dvd_right (dvd_pow (by exact_mod_cast fa : (5:ℤ) ∣ (a:ℤ)) (by decide : 2≠0)) _
  have hM : 5 ∣ M := by
    obtain ⟨i,hi⟩ := hT
    refine ⟨5*i^2+5*i+1, ?_⟩
    dsimp [M]
    rw [show T=5*i+2 by omega]
    ring
  intro f
  have fd : (a:ℤ)*5 ∣ (x:ℤ) := by rw [mul_comm]; exact_mod_cast f
  have fj := (hw.of_dvd (mul_dvd_mul_left (a:ℤ) hM)).dvd_iff.mp fd
  have h5 := (mul_dvd_mul_iff_left (show (a:ℤ) ≠ 0 by omega)).mp fj
  have hj0 : j=0 := by omega
  rw [hj0,mul_zero] at hw
  have hm := (dvd_mul_left M (a:ℤ)).trans (Int.modEq_zero_iff_dvd.mp hw)
  have me : M=16*(a:ℤ)^4+20*(a:ℤ)^2+5 := by dsimp [M,T]; ring
  rw [me] at hm
  exact_mod_cast hm

theorem no_pell_five {a y n : ℕ} (ha : 0 < a) (even : 2 ∣ a) (hy : 1 < y)
    (hn : 1 ≤ n) (h : (2*5^n)^2+1=(a^2+1)*y^2) : False := by
  have h5 : 5 ∣ 2*5^n := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : n ≠ 0)) _
  have hz : ((a^2+1)*y^2)%5 = 1 := by
    rw [← h,Nat.add_mod,Nat.pow_mod,Nat.mod_eq_zero_of_dvd h5]
  have tab : ∀ i j : Fin 5, ((i.val^2%5+1%5)%5 * (j.val^2%5))%5=1 → i.val=0 := by decide
  have fa : 5 ∣ a := by
    apply Nat.dvd_of_mod_eq_zero
    apply tab ⟨a%5, by omega⟩ ⟨y%5, by omega⟩
    simpa only [Nat.mul_mod (a^2+1),Nat.add_mod (a^2),Nat.pow_mod a,Nat.pow_mod y] using hz
  have xp : 0 < 2*5^n := by positivity
  obtain ⟨ax,hM⟩ := pell_five ha xp (by omega : 0 < y) h fa
  have lt : a < 2*5^n := by
    by_contra! he
    have le := Nat.pow_le_pow_left he 2
    have big := Nat.mul_le_mul_left (a^2+1) (show 4 ≤ y^2 from Nat.pow_le_pow_left hy 2)
    omega
  have ff : 5*a ∣ 2*5^n := by
    obtain ⟨b,hb⟩ := even
    obtain ⟨t,ht⟩ := ax
    have ht' : 5^n=b*t := by rw [hb,mul_assoc] at ht; omega
    have hv : t ∣ 5^n := by rw [ht']; exact Nat.dvd_mul_left _ _
    have ht1 : t ≠ 1 := by rintro rfl; rw [mul_one] at ht; omega
    have ft : 5 ∣ t := by
      by_contra nt
      have co := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr nt).pow_left n
      have dh := Nat.dvd_gcd hv (dvd_refl t)
      rw [co.gcd_eq_one] at dh
      exact ht1 (Nat.eq_one_of_dvd_one dh)
    rw [ht,mul_comm 5 a]
    exact Nat.mul_dvd_mul_left a ft
  have md := hM ff
  obtain ⟨j,hj⟩ := fa
  let f := 16*5^3*j^4+20*5*j^2+1
  have eq : 16*a^4+20*a^2+5 = 5*f := by dsimp [f]; rw [hj]; ring
  have f5 : ¬5 ∣ f := by dsimp [f]; omega
  have cf := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr f5).symm.pow_right n
  have fd : f ∣ 2*5^n := by rw [eq] at md; exact (Nat.dvd_mul_left _ _).trans md
  have fs := Nat.le_of_dvd (by decide : 0<2) (cf.dvd_of_dvd_mul_right fd)
  have hh : 0 < j^2 := pow_pos (by omega) _
  dsimp [f] at fs
  omega

theorem no_square_cofactor {u r p : ℕ} (e : p^2*r=4*u+1)
    (su : u%3=1) (f : 5 ∣ u) (hp : 1 < p) (hr : 1 < r) (orr : Odd r) :
    ¬ (∃ j : ℕ, u=5^j) ∨ ¬ (∃ c : ℕ, r=c^2+1) := by
  by_cases h : ∃ j : ℕ, u=5^j
  · right
    obtain ⟨j,hj⟩ := h
    rintro ⟨c,hc⟩
    have hn : j ≠ 0 := by rintro rfl; rw [pow_zero] at hj; omega
    have h2 : j%2=0 := by
      have h5 : (5:ℕ)^2 ≡ 1 [MOD 3] := by decide
      have hh := (h5.pow (j/2)).mul_left (5^(j%2))
      rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div, ← hj] at hh
      change u%3 = (5^(j%2))%3 at hh
      by_contra bad
      rw [show j%2=1 by omega] at hh
      omega
    have sq : u=(5^(j/2))^2 := by rw [← pow_mul,show j/2*2=j by omega,hj]
    have or' := Nat.odd_iff.mp orr
    have ce : 2 ∣ c := by
      rw [hc,Nat.add_mod,Nat.pow_mod] at or'
      by_contra no
      rw [show c%2=1 by omega] at or'
      omega
    have cp : 0 < c := by by_contra! bad; rw [show c=0 by omega] at hc; omega
    refine no_pell_five cp ce hp (by omega : 1 ≤ j/2) ?_
    rw [mul_pow, ← sq, ← hc,mul_comm r, e, show (2:ℕ)^2=4 by decide]
  · exact Or.inl h

/-! Assembly of the three cases -/

theorem higher_power (h1 : H1) {p m u d : ℕ} (hp : p.Prime) (bp : 100000000 < p)
    (mn : 2 ≤ m) (ho : Odd u) (su : u ∣ 9^u+1)
    (e : p^m=4*u+1) (sk : p^m ∣ 9^u+1) (uc : u%120=25)
    (hd : d=orderOf (-(9 : ZMod p))) (lo : 505 ≤ d) (dp : 4*d ∣ p-1) (du : d ∣ u)
    (exactp : p^m ∣ 9^d+1) : False := by
  obtain ⟨m17,all,pc,_⟩ := strip_power ho su hp e sk (by omega) mn
  have pm : p%480=101 := by
    have cm := all m (dvd_refl _)
    have h5 : p^m%5=1 := by omega
    have nx : ¬5 ∣ p := by
      intro h
      have := h.trans (dvd_pow_self _ (by omega : m ≠ 0))
      omega
    have h4 : p^4 ≡ 1 [MOD 5] := by
      have hh := Nat.ModEq.pow_totient ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr nx).symm
      exact hh
    have h := (h4.pow (m/4)).mul_left p
    rw [one_pow,mul_one,← pow_mul,← pow_succ',show 4*(m/4)+1=m by omega] at h
    change p^m%5=p%5 at h
    omega
  have gg (l a : ℕ) (hl : l.Prime) (em : m=a*l) :
      ∃ t : ℕ, t.Prime ∧ t ∣ u ∧ 25000000 < t ∧ l ∣ t-1 ∧
        t ∣ ∑ i ∈ Finset.range l, (p^a)^i := by
    rw [em,pow_mul] at e sk
    exact large_geometric ho su hl e sk (by omega) (by omega)
  obtain ⟨q,hq,qu,nq⟩ := h1 p m u d hp bp pm m17 all e uc hd lo dp du exactp gg
    (extra_geo bp mn ho su e sk uc)
  exact nq (local_test ho su q hq qu)

theorem complete_split (h1 : H1) (h2 : H2) (h3 : H3) {u p m r : ℕ}
    (ho : Odd u) (su : u ∣ 9^u+1) (hp : p.Prime) (op : Odd p) (mn : 2 ≤ m)
    (cp : p.Coprime r) (rp : 0 < r) (e : p^m*r=4*u+1)
    (uc : u%120=25) (sk : p^m*r ∣ 9^u+1)
    (bp : 100000000 < p) (lo : 505 ≤ orderOf (-(9 : ZMod p))) (dp : 4*orderOf (-(9 : ZMod p)) ∣ p-1) : False := by
  have co : u.Coprime (p^m*r) := by
    rw [e,add_comm,mul_comm 4,Nat.coprime_comm,Nat.coprime_add_mul_left_left]
    exact Nat.coprime_one_left u
  have pm := Nat.dvd_mul_right (p^m) r
  have pk := (dvd_pow_self p (by omega : m ≠ 0)).trans pm
  have du := (rank_iff ho).mpr (pk.trans sk)
  have exactp := exact_lift hp op ho (co.of_dvd_right pk) (by omega : 0 < m) (pm.trans sk)
  by_cases one : r=1
  · rw [one,mul_one] at e sk
    exact higher_power h1 hp bp mn ho su e sk uc rfl lo dp du exactp
  have hr : 1 < r := by omega
  have n5 : ¬5 ∣ r := by
    intro h
    have := dvd_mul_of_dvd_right h (p^m)
    omega
  have dr := complement e (dp.trans (Nat.sub_one_dvd_pow_sub_one p m)) (pow_pos hp.pos m) du
  obtain ⟨br,kind⟩ := tail_size ho su ((Nat.dvd_mul_left _ _).trans sk) (tail_odd e) hr n5 du dr lo
  have pell : (∃ j : ℕ, u=5^j) → ¬∃ c : ℕ, p^(m-2)*r=c^2+1 := by
    have eq : p^2*(p^(m-2)*r)=4*u+1 := by
      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le mn,e]
    have bx := Nat.le_mul_of_pos_left r (pow_pos hp.pos (m-2))
    exact (no_square_cofactor eq (by omega) (by omega) hp.two_le (by omega) (tail_odd eq)).resolve_left ∘
      not_not.mpr
  let D := orderOf (-(9 : ZMod (p^m*r)))
  have dD : orderOf (-(9 : ZMod p)) ∣ D := rank_trans ho sk pk
  have Du : D ∣ u := (rank_iff ho).mpr sk
  have Dp := pos_factor Du (by omega)
  obtain ⟨s, es⟩ := Du
  subst u
  have extra (hs : 1 < s) : p^m*r*s.minFac ∣ 9^D+1 := by
    have hd := (Nat.minFac_dvd s).trans (Nat.dvd_mul_left s D)
    exact (co.symm.of_dvd_right hd).mul_dvd_of_dvd_of_dvd
      (rank_shorten ho sk) (first_extra ho su hs rfl)
  by_cases pr : orderOf (-(9 : ZMod r)) ∣ r-1
  · obtain ⟨dy,dx⟩ := common ho hp op e (by omega) sk cp pr
    have xx := hp.two_le.trans (Nat.le_self_pow (by omega : m ≠ 0) p)
    obtain ⟨a,b,ap,bp',ex,ey,sab,sum,prod,sep,lb⟩ :=
      pair_plus ho su e (by omega) sk xx hr dx dy
    obtain ⟨q,hq,qu,nq⟩ := h2 p m r (orderOf (-(9 : ZMod p))) D s a b hp bp mn cp br kind rfl rfl
      lo dD dp exactp ap bp' ex ey sab sum prod lb sep uc (extra (by omega))
      (fun _ _ _ => leftover ho su sab)
      (fun _ _ => small_pair mn ho su uc ap bp' ex sab sum sep) pell
    exact nq (local_test ho su q hq qu)
  · obtain ⟨np,phi⟩ := exceptional ho hp op e (by omega) hr sk cp pr
    have nd : ¬D ∣ r-1 := fun h => pr ((rank_trans ho sk (Nat.dvd_mul_left _ _)).trans h)
    have sep := gap_order ho su (Nat.dvd_mul_right D s) dD dr nd
    have loss := large_loss hp mn hr Dp e phi
    obtain ⟨big,pattern⟩ := full_loss hp op hr np cp n5 ho su e sk uc rfl mn bp loss
    have pos := Nat.mul_le_mul_left (16*(p+1)) (show 1 ≤ p^(m-2) from pow_pos hp.pos _)
    obtain ⟨q,hq,qu,nq⟩ := h3 p m r (orderOf (-(9 : ZMod p))) D s hp bp mn cp (kind.resolve_left np) np rfl rfl
      lo dD sep dp dr exactp pr phi loss big pattern e uc (extra (by omega)) pell
    exact nq (local_test ho su q hq qu)

-- This bound is unconditional on the three new hypotheses. Here r=k/p²,
-- before the removal of any higher powers of p.
theorem lower_bounds {u p r : ℕ}
    (ho : Odd u) (su : u ∣ 9^u+1) (hp : p.Prime) (op : Odd p)
    (hw : 3^(p-1) ≡ 1 [MOD p^2]) (e : p^2*r=4*u+1)
    (pg : (p^2*r)%240=101) (sk : p^2*r ∣ 9^u+1) :
    100000000 < p ∧ 62500 < r ∧ 625000000000000000000 < p^2*r ∧
    505 ≤ orderOf (-(9 : ZMod p)) ∧ 4*orderOf (-(9 : ZMod p)) ∣ p-1 ∧ 4*orderOf (-(9 : ZMod p)) ∣ r-1 := by
  have sp := (Nat.dvd_mul_right _ _).trans sk
  have bp := big_repeated ho su hp op sp hw
  have cp := (coprime_index e).of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0))
  have dp := rank_square ho hp op cp sp
  have hd := (rank_iff ho).mpr sp
  have sd := rank_shorten ho sp
  have lo := rank_cut ho su hp (by omega) hd sd
  have lower := bound_pool ho su hp bp hd dp sd lo
  have dr := complement e (dp.trans (Nat.sub_one_dvd_pow_sub_one p 2)) (pow_pos hp.pos _) hd
  obtain ⟨hr,n5⟩ := cofactor_residue ho op e pg sk
  have sr := (Nat.dvd_mul_left _ _).trans sk
  have orr : Odd r := Nat.odd_iff.mpr (by omega)
  have br := (tail_size ho su sr orr (by omega) n5 hd dr lo).1
  have bk := Nat.mul_le_mul (Nat.pow_le_pow_left (show 100000001 ≤ p by omega) 2) br
  rw [lift_rank hp op ho cp (by decide : 0 < 2) sp] at lo dp dr
  exact ⟨lower,br,by omega,lo,dp,dr⟩

theorem split_order (h1 : H1) (h2 : H2) (h3 : H3) {u p r : ℕ}
    (ho : Odd u) (su : u ∣ 9^u+1) (hp : p.Prime) (op : Odd p)
    (hw : 3^(p-1) ≡ 1 [MOD p^2]) (e : p^2*r=4*u+1)
    (pg : (p^2*r)%240=101) (sk : p^2*r ∣ 9^u+1) : False := by
  obtain ⟨lower,_,_,lo,dp,_⟩ := lower_bounds ho su hp op hw e pg sk
  have uc : u%120=25 := by have := divisor_class ho ho su; omega
  obtain ⟨m,b,hb,mn,pos,co⟩ := power_split hp (Nat.dvd_mul_right _ _) e
  rw [hb] at e sk
  exact complete_split h1 h2 h3 ho su hp op mn co pos e uc sk lower lo dp

theorem main : H1 → H2 → H3 → OMA.R_oeis_a337828_R1.H2 := by
  intro h1 h2 h3 k p hg hp hp4 hsq hw hhalf hglobal
  let u := (k-1)/4
  have hu : Odd u := Nat.odd_iff.mpr (by dsimp [u]; omega)
  have e : k=4*u+1 := by dsimp [u]; omega
  have em : 3^((k-1)/2)+1=9^u+1 := by
    rw [show (k-1)/2=2*u by omega, pow_mul, show (3:ℕ)^2=9 by decide]
  have su := hhalf.2
  rw [em, show (k-1)/2=2*u by omega] at su
  rw [em] at hglobal
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  obtain ⟨r,hr⟩ := hsq
  rw [hr] at hglobal hg e
  exact split_order h1 h2 h3 hu ((Nat.dvd_mul_left _ _).trans su) hp op hw e hg hglobal

end OMA.R_oeis_a337828_R1_H2_R2

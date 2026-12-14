import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R2.H1.R1 of step Erdos409.erdos_409.variants.sigma_termination.R2.H1
-- Credit: @SeokhunEom

/-!
A logarithmic bound on exceptional visits and a finite prime-pair problem.

For a prime-free orbit, call a small divisor visit an index i < N where
p divides x(i) and p^(3d) ≤ x(i)^(d+1). The first hypothesis concerns
only visits in excess of 2 log p, weighted by 1/(p-1), for p ≤ N.
The second concerns finite systems of polynomial relations in primes,
without the divisor sum or an orbit condition.

Here is why they suffice. A slow block below Y^3 has no divisor between
2 and Y. This forces a product of two primes at each step. After two
steps all products are 23 modulo 24. Taking Y = L^D and doubling over
groups of Y blocks forces the indicated chains when x(L^(D+2)) ≤ L^(3D).
Thus in their absence we have x(i)^k ≥ i^(3k-1) eventually for each k.

In that regime prime divisors above the moving cutoff have summable
cost, and primes above the time horizon N contribute at most
log x(N) / log N. The cost of the first 2 log p visits to each prime
totals at most 2 log N plus an absolute constant. Comparing with the
lower exponent forces the excess to exceed c log N eventually for
every c < 1. See cubic_box, lower_growth and excess_barrier.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H1_R1

open Finset
open scoped ArithmeticFunction.sigma

/-- For some moving cutoff just above the cube root and some c < 1,
the weighted excess over two log p visits stays below c log N
for arbitrarily large N. Only prime divisors below the cutoff are counted. -/
def H1 : Prop := ∀ n : ℕ, n%3=2 ∨ n%4=3 →
  let x := fun i : ℕ => (fun m : ℕ => σ 1 m - 1)^[i] n
  ∃ d : ℕ, 0<d ∧ ∃ c : ℝ, c<1 ∧ ∀ T : ℕ, ∃ N ≥ T,
    (∑ p ∈ Nat.primesLE N,
      max 0 ((((range N).filter fun i => p ∣ x i ∧ p^(3*d) ≤ (x i)^(d+1)).card:ℝ) -
        2*Real.log p) * ((p:ℝ)-1)⁻¹) ≤ c*Real.log N

/-- Sufficiently long chains of distinct-prime pairs in the 23 class
cannot occupy such a narrow interval with polynomially bounded products. -/
def H2 : Prop := ∀ D : ℕ, 0<D → ∃ T : ℕ, ∀ L ≥ T, ¬ ∃ p q : ℕ → ℕ,
      (∀ i ≤ L, (p i).Prime ∧ (q i).Prime ∧ p i ≠ q i ∧
        L^D < p i ∧ L^D < q i ∧ p i*q i ≤ L^(3*D) ∧ (p i*q i)%24=23) ∧
      (∀ i < L, p (i+1)*q (i+1)+1 = (p i+1)*(q i+1)) ∧
      L^D * (p L*q L - p 0*q 0) < p 0*q 0

open ArithmeticFunction hiding log

/- Two consecutive semiprimes with large prime factors force the 23 class. -/

lemma divisor_gain {n d : ℕ} (hd : d ∣ n) (hd1 : 1 < d) (hlt : d < n) :
    n+d ≤ (σ 1 n - 1) := by
  have hs : ({1,d,n} : Finset ℕ) ⊆ n.divisors := by
    simp [Finset.insert_subset_iff, Nat.mem_divisors, hd, show n≠0 by omega]
  have h := Finset.sum_le_sum_of_subset (f := id) hs
  simp [show 1≠d by omega, show 1≠n by omega, hlt.ne, ← sigma_one_apply] at h
  omega

lemma prime_sigma {p : ℕ} (hp : p.Prime) : σ 1 p = p+1 := by
  simpa [sum_range_succ,Nat.add_comm] using sigma_one_apply_prime_pow (i:=1) hp

lemma grows {n : ℕ} (hn : 1<n) (hc : ¬n.Prime) : n < (σ 1 n - 1) := by
  obtain ⟨d,hd,hlo,hhi⟩ := Nat.exists_dvd_of_not_prime2 hn hc
  have := divisor_gain hd hlo hhi
  omega

lemma prime_unit {p : ℕ} (hp : p.Prime) (gt : 3 < p) : (p:ZMod 24)^2=1 := by
  have h2 : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have h3 : p.Coprime 3 := (Nat.coprime_primes hp Nat.prime_three).mpr (by omega)
  have h : p.Coprime 24 := (h2.pow_right 3).mul_right h3
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime p 24).mpr h
  rw [←hu]
  exact (by decide : ∀ v : (ZMod 24)ˣ, (v:ZMod 24)^2=1) u

lemma pair_step {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) :
    ((σ 1 (p*q) - 1 : ℕ) : ZMod 24) = ((p:ZMod 24)+1)*(q+1)-1 := by
  rw [Nat.cast_sub (sigma_pos 1 _ (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)),
    isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_primes hp hq).mpr hne),
    prime_sigma hp, prime_sigma hq]
  push_cast
  rfl

lemma table₁ : ∀ a b : ZMod 24, a^2=1 → b^2=1 →
    let c := (a+1)*(b+1)-1
    c^2=1 → c=11 ∨ c=23 := by decide
lemma table₂ : ∀ a b : ZMod 24, a^2=1 → b^2=1 → a*b=11 ∨ a*b=23 →
    a≠b ∧ (a+1)*(b+1)-1=23 := by decide
lemma square_table : ∀ a : ZMod 24, a^2=1 → (a+a^2)^2 ≠ 1 := by decide

/-- Two consecutive semiprimes with no factor 2 or 3 force the second iterate
to be 23 modulo 24. This includes repeated prime factors in the inputs. -/
theorem two_semiprimes {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (gp : 3 < p) (gq : 3<q) (gr : 3<r) (gs : 3 < s) (edge : (σ 1 (p*q) - 1)=r*s) :
    (σ 1 (r*s) - 1) % 24 = 23 := by
  have hu := prime_unit hp gp
  have hv := prime_unit hq gq
  have hw := prime_unit hr gr
  have hz := prime_unit hs gs
  have hunit : ((r:ZMod 24)*s)^2 = 1 := by rw [mul_pow,hw,hz,mul_one]
  have hne : p≠q := by
    rintro rfl
    have hh : (σ 1 (p*p) - 1)=p+p^2 := by
      rw [←sq, sigma_one_apply_prime_pow hp]
      simp [sum_range_succ, Nat.add_comm]; omega
    rw [hh] at edge
    have eq := congrArg (fun n : ℕ => (n : ZMod 24)) edge
    push_cast at eq
    exact square_table _ hu (eq ▸ hunit)
  have he := pair_step hp hq hne
  rw [edge,Nat.cast_mul] at he
  have ha := table₁ _ _ hu hv (he ▸ hunit)
  rw [←he] at ha
  obtain ⟨hne2, out⟩ := table₂ _ _ hw hz ha
  have h := (pair_step hr hs (fun h => hne2 (congrArg (fun z : ℕ => (z : ZMod 24)) h))).trans out
  exact (ZMod.natCast_eq_natCast_iff _ 23 24).mp h

/- A small relative increment in a cubic box forces two prime factors. -/

lemma gain_of_dvd {x y q : ℕ} (xp : 1 < x) (xy : x<y) (st : y+1=σ 1 x)
    (ql : 1 < q) (dvd : q∣x) : x ≤ q*(y-x) := by
  obtain ⟨d,eq⟩ := dvd
  have dp : 0<d := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at eq; omega)
  have lt : d<x := by rw [eq]; simpa using Nat.mul_lt_mul_of_pos_right ql dp
  suffices d≤y-x from eq.le.trans (Nat.mul_le_mul_left _ this)
  by_cases one : d=1
  · omega
  have dvd : d ∣ x := by rw [eq]; exact dvd_mul_left _ _
  have := divisor_gain dvd (by omega) lt
  omega

lemma large_factors {Y n : ℕ} (pos : 1<n) (cap : n≤Y^3) (np : ¬n.Prime)
    (large : ∀ q : ℕ, 1<q → q∣n → Y<q) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Y < p ∧ Y<q ∧ n=p*q := by
  let p := n.minFac
  let q := n/p
  have pp : p.Prime := Nat.minFac_prime pos.ne'
  have le : p≤q := Nat.minFac_le_div (by omega) np
  have eq : p*q=n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have pl := large p pp.one_lt (Nat.minFac_dvd n)
  have qp : 1<q := pp.one_lt.trans_le le
  have pq : q.Prime := by
    by_contra h
    have r : q.minFac ∣ n := (Nat.minFac_dvd q).trans (eq ▸ dvd_mul_left _ _)
    have z := large q.minFac (Nat.minFac_prime qp.ne').one_lt r
    have sq : Y^2 < q := (Nat.pow_lt_pow_left z (by decide : 2≠0)).trans_le
      (Nat.minFac_sq_le_self qp.le h)
    have g : Y*Y^2 < p*q := Nat.mul_lt_mul_of_le_of_lt pl.le sq pp.pos
    rw [eq,show Y*Y^2=Y^3 by ring] at g
    omega
  exact ⟨p,q,pp,pq,pl,pl.trans_le le,eq.symm⟩

theorem short_pairs {x : ℕ → ℕ} {Y b L : ℕ}
    (mono : StrictMono x) (pos : ∀ i, 1<x i) (st : ∀ i, x (i+1)+1=σ 1 (x i))
    (np : ∀ i, ¬(x i).Prime)
    (cap : x (b+(L+3)) ≤ Y^3) (slow : Y*(x (b+(L+3))-x b)<x b) :
    ∃ p q : ℕ → ℕ, ∀ i ≤ L+2, (p i).Prime ∧ (q i).Prime ∧
      Y < p i ∧ Y < q i ∧ x (b+i) = p i*q i := by
  have f (i : ℕ) (hi : i≤L+2) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Y < p ∧ Y<q ∧
      x (b+i)=p*q := by
    apply large_factors (pos _) ((mono.monotone (show b+i≤b+(L+3) by omega)).trans cap) (np _)
    intro q hq dvd
    by_contra! small
    have u := mono.monotone (show b ≤ b+i by omega)
    have v := mono.monotone (show (b+i).succ ≤ b+(L+3) by omega)
    have g := gain_of_dvd (pos _) (mono (Nat.lt_succ_self _)) (st _) hq dvd
    exact slow.not_ge (u.trans (g.trans (Nat.mul_le_mul small (by omega))))
  choose! p q h using f
  exact ⟨p,q,h⟩

/- Extract prime pairs in a single short interval with prescribed arithmetic relations. -/

theorem short_chain {x : ℕ → ℕ} {Y b L : ℕ} (yp : 3 ≤ Y)
    (mono : StrictMono x) (pos : ∀ i, 1<x i) (st : ∀ i, x (i+1)+1=σ 1 (x i))
    (np : ∀ i, ¬(x i).Prime)
    (cap : x (b+(L+3)) ≤ Y^3) (slow : Y*(x (b+(L+3))-x b)<x b) :
    x (b+2)%24=23 ∧ ∃ p q : ℕ → ℕ,
      (∀ i ≤ L, (p i).Prime ∧ (q i).Prime ∧ p i ≠ q i ∧
        Y < p i ∧ Y < q i ∧ p i*q i ≤ Y^3 ∧ (p i*q i)%24=23) ∧
      (∀ i < L, p (i+1)*q (i+1)+1 = (p i+1)*(q i+1)) ∧
      Y * (p L*q L - p 0*q 0) < p 0*q 0 := by
  obtain ⟨p,q,rows⟩ := short_pairs mono pos st np cap slow
  have step (i : ℕ) : σ 1 (x i)-1=x (i+1) := by rw [←st,Nat.add_sub_cancel]
  have mod24 (i : ℕ) (hi : i≤L) : x (b+(i+2))%24=23 := by
    obtain ⟨pp,pq,gp,gq,e⟩ := rows i (by omega)
    obtain ⟨pr,ps,gr,gs,f⟩ := rows (i+1) (by omega)
    have edge : σ 1 (p i*q i)-1=p (i+1)*q (i+1) := by
      rw [←e,step,Nat.add_assoc]
      exact f
    rw [show b+(i+2)=b+(i+1)+1 by omega,←step,f]
    exact two_semiprimes pp pq pr ps (yp.trans_lt gp) (yp.trans_lt gq)
      (yp.trans_lt gr) (yp.trans_lt gs) edge
  have neq (i : ℕ) (hi : i≤L) : p (i+2) ≠ q (i+2) := by
    have m := mod24 i hi
    have z := (rows (i+2) (by omega)).2.2.2.2
    intro h
    rw [h] at z
    exact OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2.nonsquare
      (n:=x (b+(i+2))) (Or.inr (by omega)) _ z.symm
  refine ⟨mod24 0 (Nat.zero_le _),fun i => p (i+2),fun i => q (i+2),?_,?_,?_⟩
  · intro i hi
    obtain ⟨pp,pq,gp,gq,e⟩ := rows (i+2) (by omega)
    refine ⟨pp,pq,neq i hi,gp,gq,?_⟩
    rw [←e]
    exact ⟨(mono.monotone (by omega)).trans cap,mod24 i hi⟩
  · intro i hi
    obtain ⟨pp,pq,_,_,e⟩ := rows (i+2) (by omega)
    have f := (rows (i+1+2) (by omega)).2.2.2.2
    rw [←f,show b+(i+1+2)=b+(i+2)+1 by omega,st,e,
      isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_primes pp pq).mpr (neq i hi.le)),
      prime_sigma pp,prime_sigma pq]
  · rw [←(rows (L+2) le_rfl).2.2.2.2,←(rows (0+2) (by omega)).2.2.2.2]
    have a := mono.monotone (show b≤b+(0+2) by omega)
    have c := mono.monotone (show b+(L+2)≤b+(L+3) by omega)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left Y (by omega)) (slow.trans_le a)

/- Doubling over consecutive blocks of uniformly large relative growth. -/

lemma double_block {x : ℕ → ℕ} {Y b B : ℕ} (yp : 0<Y) (mono : Monotone x)
    (g : ∀ j<Y, x (b+B*j) ≤ Y*(x (b+B*j+B)-x (b+B*j))) :
    2*x b ≤ x (b+B*Y) := by
  let y (j : ℕ) := x (b+B*j)
  have ym : Monotone y := fun i j h => mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)
  have lower : ∑ _ ∈ range Y, x b ≤ ∑ j ∈ range Y, Y*(y (j+1)-y j) := by
    apply sum_le_sum
    intro j hj
    dsimp [y]
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact (mono (Nat.le_add_right b _)).trans (g j (mem_range.mp hj))
  rw [sum_const,card_range,smul_eq_mul,←Finset.mul_sum,sum_range_tsub ym] at lower
  have h := Nat.le_of_mul_le_mul_left lower yp
  simp only [y,mul_zero,add_zero] at h
  have := mono (Nat.le_add_right b (B*Y))
  omega

theorem double_many {x : ℕ → ℕ} {Y B : ℕ} (yp : 0<Y) (mono : Monotone x) (xp : 1<x 0)
    (m : ℕ) (g : ∀ b, b+B ≤ B*Y*m → x b ≤ Y*(x (b+B)-x b)) :
    2^m ≤ x (B*Y*m) := by
  induction m with
  | zero => simpa using xp.le
  | succ m ih =>
    have u := Nat.mul_le_mul_left (B*Y) (Nat.le_succ m)
    have v := ih (fun b h => g b (h.trans u))
    rw [pow_succ',Nat.mul_succ]
    apply (Nat.mul_le_mul_left 2 v).trans
    apply double_block yp mono
    intro j hj
    apply g
    rw [Nat.mul_succ (B*Y),Nat.add_assoc,←Nat.mul_succ B]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hj) _

/- A polynomial window in a cubic box, from a single low endpoint. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma succ_pow_le {k : ℕ} (hk : 1 ≤ k) (a : ℕ) : (a + 1) ^ k ≤ k ^ k * 2 ^ a := by
  set q := a / k
  have hq : k * q ≤ a := Nat.mul_div_le a k
  have ha : a + 1 ≤ k * (q + 1) := Nat.lt_mul_div_succ a (show 0 < k by omega)
  have hq2 : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
  calc (a + 1) ^ k ≤ (k * (q + 1)) ^ k := Nat.pow_le_pow_left ha k
    _ = k ^ k * (q + 1) ^ k := by rw [mul_pow]
    _ ≤ k ^ k * (2 ^ q) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq2 k)
    _ = k ^ k * 2 ^ (k * q) := by rw [← pow_mul, mul_comm q k]
    _ ≤ k ^ k * 2 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hq)

lemma exp_box {L d : ℕ} (hi : (2*(d+1))^(d+1) < L) : L^d < 2^(L/2) := by
  have lp : 0<L := Nat.zero_le _ |>.trans_lt hi
  have h : L^(d+1) ≤ (2*(d+1))^(d+1)*2^(L/2) := by
    apply (Nat.pow_le_pow_left (show L≤2*(L/2+1) by omega) (d+1)).trans
    rw [mul_pow,mul_pow,mul_assoc]
    exact Nat.mul_le_mul_left _ (succ_pow_le (Nat.succ_pos d) _)
  rw [pow_succ'] at h
  exact lt_of_mul_lt_mul_left
    (h.trans_lt (Nat.mul_lt_mul_of_pos_right hi (by positivity))) (Nat.zero_le _)

theorem cubic_box {x : ℕ → ℕ} {L D : ℕ}
    (mono : StrictMono x) (pos : ∀ i, 1<x i) (st : ∀ i, x (i+1)+1=σ 1 (x i))
    (np : ∀ i, ¬(x i).Prime)
    (dp : 0<D) (lp : 3≤L) (huge : (2*(3*D+1))^(3*D+1) < L)
    (cap : x (L^(D+2)) ≤ L^(3*D)) :
    (∃ i, x i%24=23) ∧ ∃ p q : ℕ → ℕ,
      (∀ i ≤ L, (p i).Prime ∧ (q i).Prime ∧ p i ≠ q i ∧
        L^D < p i ∧ L^D < q i ∧ p i*q i ≤ L^(3*D) ∧ (p i*q i)%24=23) ∧
      (∀ i < L, p (i+1)*q (i+1)+1 = (p i+1)*(q i+1)) ∧
      L^D * (p L*q L - p 0*q 0) < p 0*q 0 := by
  have y : 3≤L^D := lp.trans (Nat.le_self_pow dp.ne' _)
  have top : (L+3)*L^D*(L/2) ≤ L^(D+2) := by
    rw [pow_add,mul_comm (L+3),mul_assoc]
    apply Nat.mul_le_mul_left
    have := Nat.mul_le_mul (show L+3≤2*L by omega) (show 2*(L/2)≤L by omega)
    nlinarith
  have box : L^(3*D) = (L^D)^3 := by rw [←pow_mul,mul_comm 3]
  by_contra bad
  apply (exp_box huge).not_ge
  apply le_trans _ ((mono.monotone top).trans cap)
  apply double_many (by omega) mono.monotone (pos 0)
  intro b h
  by_contra! slow
  have bound := (mono.monotone (h.trans top)).trans cap
  rw [box] at bound
  obtain ⟨m,p,q,r,e,f⟩ := short_chain y mono pos st np bound slow
  rw [←box] at r
  exact bad ⟨⟨b+2,m⟩,p,q,r,e,f⟩

/- The lower exponent is at least three in the absence of polynomial prime chains. -/

lemma scale_root {d T N : ℕ} (dp : 0<d) (large : (2^d+T+2)^d ≤ N) :
    ∃ L : ℕ, T≤L ∧ 1<L ∧ L^d≤N ∧ N≤L^(d+1) := by
  let L := Nat.nthRoot d N
  have y : 2^d+T+2 ≤ L := (Nat.le_nthRoot_iff dp.ne').mpr large
  have low : L^d ≤ N := (Nat.le_nthRoot_iff dp.ne').mp (le_refl L)
  have high : N < (L+1)^d :=
    lt_of_not_ge fun h => (Nat.lt_succ_self L).not_ge ((Nat.le_nthRoot_iff dp.ne').mpr h)
  have tl : T≤L := ((Nat.le_add_left ..).trans (Nat.le_add_right ..)).trans y
  have lp : 2≤L := (Nat.le_add_left ..).trans y
  refine ⟨L,tl,lp,low,high.le.trans ?_⟩
  apply (Nat.pow_le_pow_left (show L+1 ≤ L*2 by rw [mul_two]; exact Nat.add_le_add_left (Nat.le_trans (by decide : 1≤2) lp) _) d).trans
  rw [mul_pow,pow_succ]
  exact Nat.mul_le_mul_left _ (by omega)

theorem lower_growth {x : ℕ → ℕ}
    (mono : StrictMono x) (pos : ∀ i, 1<x i) (st : ∀ i, x (i+1)+1=σ 1 (x i))
    (np : ∀ i, ¬(x i).Prime)
    (outside : H2 ∨ ∀ i, x i%24 ≠ 23) :
    ∀ k : ℕ, 0<k → ∃ I : ℕ, ∀ i ≥ I, i^(3*k-1) ≤ (x i)^k := by
  intro k hk
  let D := 9*k
  have dp : 0<D := by unfold D; omega
  have unbounded : ∃ T : ℕ, ∀ L ≥ T, L^(3*D) ≤ x (L^(D+2)) := by
    have alt : ∃ T : ℕ, ∀ L ≥ T, ¬ ((∃ i, x i%24=23) ∧ ∃ p q : ℕ → ℕ,
      (∀ i ≤ L, (p i).Prime ∧ (q i).Prime ∧ p i ≠ q i ∧
        L^D < p i ∧ L^D < q i ∧ p i*q i ≤ L^(3*D) ∧ (p i*q i)%24=23) ∧
      (∀ i < L, p (i+1)*q (i+1)+1 = (p i+1)*(q i+1)) ∧
      L^D * (p L*q L - p 0*q 0) < p 0*q 0) := by
      rcases outside with h|h
      · obtain ⟨T,t⟩ := h D dp
        exact ⟨T,fun L hl ch => t L hl ch.2⟩
      exact ⟨0,fun _ _ ch => ch.1.elim h⟩
    obtain ⟨T,t⟩ := alt
    refine ⟨T + (2*(3*D+1))^(3*D+1) + 3,?_⟩
    intro L hl
    by_contra! hh
    exact t L (by omega) (cubic_box mono pos st np dp (by omega) (by omega) hh.le)
  obtain ⟨T,t⟩ := unbounded
  refine ⟨(2^(D+2)+T+2)^(D+2),?_⟩
  intro i hi
  obtain ⟨L,tl,lp,lo,h⟩ := scale_root (by omega : 0<D+2) hi
  have ex : (D+3)*(3*k-1) ≤ (3*D)*k := by
    have eq := congrArg (fun n : ℕ => (D+3)*n) (Nat.sub_add_cancel (show 1≤3*k by omega))
    dsimp [D] at *
    nlinarith only [eq]
  apply (Nat.pow_le_pow_left h (3*k-1)).trans
  apply le_trans _ (Nat.pow_le_pow_left ((t L tl).trans (mono.monotone lo)) k)
  rw [←pow_mul,←pow_mul]
  exact Nat.pow_le_pow_right (by omega) ex

open Real Filter

/- A sharp elementary prime sum, with credit to the original LTS proof. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Green46.green_46.variants.lower.R3.H2.R1.H2.lean#L213-L226 (via LTS Wiki)
lemma sum_log_prime_divisors_le_log {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    (∑ p ∈ N.primesLE, if p ∣ n then Real.log p else 0) ≤ Real.log n := by
  have hfilter : N.primesLE.filter (fun p => p ∣ n) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.1.2, h.2, hn.ne'⟩,
      fun h => ⟨⟨(Nat.le_of_dvd hn h.2.1).trans hnN, h.1⟩, h.2.1⟩⟩
  rw [← Finset.sum_filter, hfilter, ← Real.log_prod (fun p hp =>
    Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero)]
  apply Real.log_le_log
  · exact Finset.prod_pos fun p hp =>
      Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos
  · rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Green46.green_46.variants.lower.R3.H2.R1.H2.lean#L229-L269 (via LTS Wiki)
theorem sum_prime_log_div_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ N.primesLE, Real.log p / p) ≤ Real.log N + Real.log 4 := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hcount (p : ℕ) (_hp : p ∈ N.primesLE) :
      (N : ℝ) / p - 1 ≤ (N / p : ℕ) := by
    simpa only [Nat.floor_div_natCast, Nat.floor_natCast] using
      (Nat.sub_one_lt_floor ((N : ℝ) / p)).le
  have hsum : (∑ p ∈ N.primesLE, ((N / p : ℕ) : ℝ) * Real.log p) ≤
      (N : ℝ) * Real.log N := by
    calc
      _ = ∑ p ∈ N.primesLE, ∑ n ∈ Finset.range N,
          if p ∣ n + 1 then Real.log p else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        rw [← Nat.card_multiples N p, ← Finset.sum_boole]
        simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
      _ = ∑ n ∈ Finset.range N, ∑ p ∈ N.primesLE,
          if p ∣ n + 1 then Real.log p else 0 := Finset.sum_comm
      _ ≤ ∑ n ∈ Finset.range N, Real.log N := by
        apply Finset.sum_le_sum
        intro n hn
        have hnN : n + 1 ≤ N := by simpa using Finset.mem_range.mp hn
        exact (sum_log_prime_divisors_le_log (by omega : 0 < n + 1) hnN).trans
          (Real.log_le_log (by positivity) (by exact_mod_cast hnN))
      _ = (N : ℝ) * Real.log N := by simp
  have hlower : (N : ℝ) * (∑ p ∈ N.primesLE, Real.log p / p) -
      Chebyshev.theta N ≤ (N : ℝ) * Real.log N := by
    apply le_trans _ hsum
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have h := mul_le_mul_of_nonneg_right (hcount p hp)
      (Nat.mem_primesLE.mp hp).2.log_pos.le
    calc
      (N : ℝ) * (Real.log p / p) - Real.log p =
        ((N : ℝ) / p - 1) * Real.log p := by ring
      _ ≤ _ := h
  have htheta := Chebyshev.theta_le_log4_mul_x hNr.le
  apply (mul_le_mul_iff_right₀ hNr).mp
  nlinarith

/- Correcting the weight from reciprocal primes to reciprocal predecessors. -/

lemma layer (j : ℕ) :
    ∑ p ∈ Nat.primesLE (2^(j+1)), (log p/(p*((p:ℝ)-1))) ≤
      (∑ p ∈ Nat.primesLE (2^j), (log p/(p*((p:ℝ)-1)))) + 2*log 4*(1/2:ℝ)^j := by
  let P := Nat.primesLE (2^(j+1))
  let Q := Nat.primesLE (2^j)
  have sub : Q ⊆ P := fun p h => by
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primesLE.mpr ⟨le.trans (by rw [pow_succ]; omega),pr⟩
  have D := sum_sdiff sub (f:=fun p : ℕ => log p/(p*((p:ℝ)-1)))
  have M : ∑ p ∈ P \ Q, (log p/(p*((p:ℝ)-1)))*(2:ℝ)^(2*j) ≤ ∑ p ∈ P, log p := by
    apply le_trans (sum_le_sum (g:=fun p : ℕ => log p) ?_)
    · exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p hp _ => log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le))
    · intro p h
      obtain ⟨hp,out⟩ := mem_sdiff.mp h
      have pr := (Nat.mem_primesLE.mp hp).2
      have lt : 2^j < p := by by_contra! no; exact out (Nat.mem_primesLE.mpr ⟨no,pr⟩)
      have a : (2:ℝ)^j+1 ≤ p := by exact_mod_cast lt
      have size : (2:ℝ)^(2*j)≤(p:ℝ)*(p-1) := by
        rw [two_mul,pow_add]; exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have lg : 0≤log p := log_nonneg (by exact_mod_cast pr.one_lt.le)
      have both : 0<(p:ℝ)*(p-1) := by
        have z : (1:ℝ) < p := by exact_mod_cast pr.one_lt
        positivity
      rw [div_mul_eq_mul_div,div_le_iff₀ both]
      exact mul_le_mul_of_nonneg_left size lg
  rw [←sum_mul,←Chebyshev.theta_eq_sum_primesLE_log] at M
  have b := M.trans (Chebyshev.theta_le_log4_mul_x (by positivity))
  push_cast at b
  have g : ∑ p ∈ P \ Q, (log p/(p*((p:ℝ)-1))) ≤ 2*log 4*(1/2:ℝ)^j := by
    apply le_of_mul_le_mul_right (a:=(2:ℝ)^(2*j)) _ (by positivity)
    convert b using 1
    rw [two_mul,pow_add,one_div,inv_pow,pow_succ]
    field_simp
    rw [two_mul,pow_add]; ring
  linarith only [g,D]

theorem sharp_log_mass (k : ℕ) :
    ∑ p ∈ Nat.primesLE (2^k), log p*((p:ℝ)-1)⁻¹ ≤ log (2^k:ℕ)+5*log 4 := by
  have sum (j : ℕ) :
      (∑ p ∈ Nat.primesLE (2^j), (log p/(p*((p:ℝ)-1)))) ≤ 2*log 4*∑ i ∈ range j, (1/2:ℝ)^i := by
    induction j with
    | zero =>
      have e : Nat.primesLE 1=∅ := by decide
      simp [e]
    | succ j ih => have b := layer j; rw [sum_range_succ]; linarith
  have b := (sum k).trans (mul_le_mul_of_nonneg_left (sum_geometric_two_le k) (show 0≤2*log 4 by positivity))
  have eq : (∑ p ∈ Nat.primesLE (2^k),log p*((p:ℝ)-1)⁻¹)=
      (∑ p ∈ Nat.primesLE (2^k),log p/(p:ℝ)) + ∑ p ∈ Nat.primesLE (2^k),(log p/(p*((p:ℝ)-1))) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    have pr := (Nat.mem_primesLE.mp hp).2
    have a : (p:ℝ)≠0 := by exact_mod_cast pr.ne_zero
    have z : (p:ℝ)-1≠0 := by
      have c : (1:ℝ) < p := by exact_mod_cast pr.one_lt
      linarith
    field_simp
    ring
  linarith only [eq,b,sum_prime_log_div_le (N:=2^k) (by exact Nat.one_le_pow _ _ (by decide))]

/- Upper growth in terms of distinct prime divisors, including a cutoff at N. -/

lemma charges {p : ℕ} (hp : p.Prime) : 0<((p:ℝ)-1)⁻¹ ∧ ((p:ℝ)-1)⁻¹≤2*(p:ℝ)⁻¹ := by
  have lo : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  constructor
  · exact inv_pos.mpr (by linarith)
  · rw [←one_div,←div_eq_mul_inv,div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

lemma geometric {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ j ∈ range (k+1), (p:ℝ)^j) ≤ (p:ℝ)^k*(1+((p:ℝ)-1)⁻¹) := by
  have lo : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have one : (p:ℝ)≠1 := by linarith
  have eq : (p:ℝ)*((p:ℝ)-1)⁻¹=1+((p:ℝ)-1)⁻¹ := by field_simp; ring
  induction k with
  | zero => simp [hp.one_lt.le]
  | succ k ih =>
    rw [sum_range_succ,pow_succ]
    nlinarith only [ih,congrArg (fun v : ℝ => (p:ℝ)^k*v) eq]

theorem step_bound (n : ℕ) (hn : 1<n) (hc : ¬ n.Prime) :
    log ((σ 1 n - 1 : ℕ)) ≤ log n + ∑ p ∈ n.primeFactors, ((p:ℝ)-1)⁻¹ := by
  have nz : n≠0 := by omega
  have baseN : (∏ p ∈ n.primeFactors, p^(n.factorization p))=n := Nat.prod_factorization_pow_eq_self nz
  have base : (∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p))=(n:ℝ) := by exact_mod_cast baseN
  have s := sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) nz
  simp only [mul_one] at s
  have sr : ((σ 1 n:ℕ):ℝ) = ∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p+1), (p:ℝ)^i := by exact_mod_cast s
  have prod : ((σ 1 n - 1 : ℕ):ℝ)≤n*∏ p ∈ n.primeFactors, (1+((p:ℝ)-1)⁻¹) := by
    have first : (σ 1 n - 1 : ℕ)≤σ 1 n := Nat.sub_le ..
    calc
      _ ≤ ((σ 1 n:ℕ):ℝ) := by exact_mod_cast first
      _ = _ := sr
      _ ≤ ∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p)*(1+((p:ℝ)-1)⁻¹) :=
        prod_le_prod (by intros; positivity) (fun p h => geometric (Nat.prime_of_mem_primeFactors h) _)
      _ = _ := by rw [prod_mul_distrib,base]
  have pp : 0<((σ 1 n - 1 : ℕ):ℝ) := by exact_mod_cast (show 0<(σ 1 n - 1 : ℕ) from (by omega : 0<n).trans_le (grows hn hc).le)
  have g := log_le_log pp prod
  rw [log_mul (by positivity) (prod_ne_zero_iff.mpr (by intro p hp; have := (charges (Nat.prime_of_mem_primeFactors hp)).1; positivity)),log_prod (by intro p hp; have := (charges (Nat.prime_of_mem_primeFactors hp)).1; positivity)] at g
  refine g.trans (add_le_add_right ?_ _)
  apply sum_le_sum
  intro p hp
  have h := (charges (Nat.prime_of_mem_primeFactors hp)).1
  simpa using log_le_sub_one_of_pos (show (0:ℝ)<1+((p:ℝ)-1)⁻¹ by positivity)

lemma radical_log {x : ℕ} (xp : 0<x) :
    ∑ p ∈ x.primeFactors, log p ≤ log x := by
  rw [←log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  apply log_le_log (prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
  simpa only [Nat.cast_prod] using (Nat.cast_le (α:=ℝ)).mpr (Nat.le_of_dvd xp x.prod_primeFactors_dvd)

lemma tail {x N : ℕ} (xp : 0<x) (ng : 1<N) :
    ∑ p ∈ x.primeFactors with N < p, ((p:ℝ)-1)⁻¹ ≤ log x/((N:ℝ)*log N) := by
  have nl : (0:ℝ)<log N := log_pos (by exact_mod_cast ng)
  have pos : (0:ℝ)<N*log N := by positivity
  apply (le_div_iff₀ pos).mpr
  rw [sum_mul]
  apply le_trans (sum_le_sum (g:=fun p : ℕ => log p) ?_)
  · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p h _ => log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt.le))).trans (radical_log xp)
  · intro p h
    have g := (mem_filter.mp h).2
    have low : (N:ℝ)≤(p:ℝ)-1 := by
      have a : (N:ℝ)+1 ≤ p := by exact_mod_cast g
      linarith
    have np : (0:ℝ)<N := by positivity
    have logle := log_le_log (show 0<(N:ℝ) by positivity) (show (N:ℝ) ≤ p by exact_mod_cast g.le)
    rw [mul_comm,←div_eq_mul_inv, div_le_iff₀ (by linarith : (0:ℝ) < p-1)]
    calc (N:ℝ)*log N≤((p:ℝ)-1)*log p := mul_le_mul low logle nl.le (by linarith)
         _ = _ := mul_comm ..

/- At most two prime divisors exceed the moving cutoff. Their reciprocal costs are summable. -/

lemma distant_two {x d : ℕ} (xp : 1<x) :
    ((x).primeFactors.filter (fun p => (x)^(d+1) < p^(3*d))).card ≤ 2 := by
  let S := (x).primeFactors.filter (fun p => (x)^(d+1) < p^(3*d))
  have lp : 0<log x := log_pos (by exact_mod_cast xp)
  have term (p : ℕ) (hp : p∈S) : log x < 3*log p := by
    have b := (mem_filter.mp hp).2
    have c : x < p^3 := by
      by_contra! ge
      rw [pow_mul] at b
      exact b.not_ge ((Nat.pow_le_pow_left ge d).trans
        (Nat.pow_le_pow_right xp.le (Nat.le_succ _)))
    have l := log_lt_log (show 0<(x:ℝ) by positivity) (show (x:ℝ)<(p:ℝ)^3 by exact_mod_cast c)
    simpa only [log_pow,Nat.cast_ofNat] using l
  have sub : S ⊆ x.primeFactors := filter_subset ..
  have b := (sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => log p) sub
    (fun p h _ => log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt.le))).trans
    (radical_log xp.ne_zero.bot_lt)
  change ∑ p ∈ S, log p ≤ log x at b
  change S.card≤2
  by_contra! many
  have a := sum_lt_sum_of_nonempty (card_pos.mp (by omega : 0<S.card)) term
  rw [sum_const,nsmul_eq_mul,←mul_sum] at a
  have c : (3:ℝ)≤S.card := by exact_mod_cast many
  linarith only [a,b,mul_le_mul_of_nonneg_right c lp.le]

lemma distant_index {x d i p : ℕ} (low : i^(3*d-1) ≤ x^d)
    (high : x^(d+1) < p^(3*d)) :
    i^((3*d-1)*(d+1)) ≤ p^(3*d*d) := by
  rw [pow_mul,pow_mul p]
  apply (Nat.pow_le_pow_left low _).trans
  rw [←pow_mul,mul_comm d, pow_mul]
  exact Nat.pow_le_pow_left high.le _

/- A finite total error above any fixed exponent strictly greater than one third. -/

theorem distant_cost {x : ℕ → ℕ} {d : ℕ} (dp : 0<d) (pos : ∀ i, 1<x i)
    (lower : ∃ I : ℕ, ∀ i ≥ I, i^(3*d-1) ≤ (x i)^d) :
    ∃ C : ℝ, ∀ N, ∑ i ∈ range N, (∑ p ∈ (x i).primeFactors.filter (fun p => (x i)^(d+1) < p^(3*d)), ((p:ℝ)-1)⁻¹) ≤ C := by
  let A := (3*d-1)*(d+1)
  let B := 3*d*d
  have bp : 0<B := by unfold B; positivity
  have ba : B<A := by
    have e := congrArg (fun n : ℕ => n * (d+1)) (Nat.sub_add_cancel (show 1≤3*d by omega))
    dsimp only [A,B]
    nlinarith only [e,dp]
  let a := (A:ℝ)/B
  have bp' : (0:ℝ)<B := by exact_mod_cast bp
  have ap : 1<a := (one_lt_div bp').mpr (by exact_mod_cast ba)
  let row (i : ℕ) := (∑ p ∈ (x i).primeFactors.filter (fun p => (x i)^(d+1) < p^(3*d)), ((p:ℝ)-1)⁻¹)
  have non (i : ℕ) : 0 ≤ row i :=
    sum_nonneg fun _ hp => (charges (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).1.le
  suffices h : Summable row from ⟨∑' i, row i,fun N => h.sum_le_tsum (range N) (fun i _ => non i)⟩
  obtain ⟨I,hI⟩ := lower
  apply Summable.of_norm_bounded_eventually ((Real.summable_nat_rpow_inv.mpr ap).mul_left 4)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (I+1)] with i late
  have xp := pos i
  have ip : (0:ℝ) < i := by exact_mod_cast (by omega : 0 < i)
  let y := (i:ℝ)^a
  have yp : 0<y := rpow_pos_of_pos ip _
  have term (p : ℕ) (hp : p ∈ (x i).primeFactors.filter (fun p => (x i)^(d+1) < p^(3*d))) : ((p:ℝ)-1)⁻¹ ≤ 2*y⁻¹ := by
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors h
    have v : y^B ≤ (p:ℝ)^B := by
      dsimp only [y]
      rw [←rpow_mul_natCast ip.le,show a*(B:ℝ)=A from div_mul_cancel₀ _ bp'.ne',rpow_natCast]
      exact_mod_cast distant_index (hI i (by omega)) hp
    have l := (pow_le_pow_iff_left₀ yp.le (Nat.cast_nonneg p) bp.ne').mp v
    exact (charges pr).2.trans (mul_le_mul_of_nonneg_left (inv_anti₀ yp l) (by norm_num))
  rw [Real.norm_eq_abs,abs_of_nonneg (non i)]
  have z := sum_le_sum term
  rw [sum_const,nsmul_eq_mul] at z
  have bound : (((x i).primeFactors.filter (fun p => (x i)^(d+1) < p^(3*d))).card:ℝ)≤2 := by exact_mod_cast distant_two (d:=d) xp
  change row i ≤ 4*y⁻¹
  change row i ≤ _ at z
  nlinarith only [z,mul_le_mul_of_nonneg_right bound (inv_pos.mpr yp).le]

/- Split the one-step cost into visits, the distant error, and the cutoff tail. -/

lemma split_step {x N : ℕ} (xp : 1<x) (np : ¬x.Prime) (ng : 1<N) (d : ℕ) :
    log (σ 1 x - 1 : ℕ) ≤ log x +
      (∑ p ∈ Nat.primesLE N, if p ∣ x ∧ p^(3*d) ≤ (x)^(d+1) then ((p:ℝ)-1)⁻¹ else 0) +
      (∑ p ∈ (x).primeFactors.filter (fun p => (x)^(d+1) < p^(3*d)), ((p:ℝ)-1)⁻¹) + log x/((N:ℝ)*log N) := by
  let P := x.primeFactors
  let f := fun p : ℕ => ((p:ℝ)-1)⁻¹
  let R := P.filter fun p => p^(3*d)≤x^(d+1)
  have sub : R.filter (·≤N) ⊆ (Nat.primesLE N).filter (fun p => p ∣ x ∧ p^(3*d) ≤ (x)^(d+1)) := by
    intro p h
    obtain ⟨mem,le⟩ := mem_filter.mp h
    obtain ⟨h,g⟩ := mem_filter.mp mem
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp h
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨le,pr⟩,dv,g⟩
  have a := sum_le_sum_of_subset_of_nonneg (f:=f) sub
    (fun p hp _ => (charges (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).1.le)
  conv_rhs at a => rw [sum_filter]
  have sub' : R.filter (N<·) ⊆ P.filter (N<·) := filter_subset_filter _ (filter_subset ..)
  have b := (sum_le_sum_of_subset_of_nonneg (f:=f) sub' (fun _ hp _ =>
    (charges (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).1.le)).trans
    (tail (by omega : 0<x) ng)
  have c := sum_filter_add_sum_filter_not P (fun p => p^(3*d)≤x^(d+1)) f
  have e := sum_filter_add_sum_filter_not R (·≤N) f
  simp only [not_le] at c e
  have g := step_bound x xp np
  dsimp only [P,R,f] at a b c e
  linarith only [a,b,c,e,g]

/- Summing the log increments and counting visits only once for each prime and term. -/

theorem total_price {x : ℕ → ℕ} {d : ℕ} (dp : 0<d)
    (mono : StrictMono x) (pos : ∀ i, 1<x i) (st : ∀ i, x (i+1)+1=σ 1 (x i))
    (np : ∀ i, ¬(x i).Prime)
    (lower : ∃ I : ℕ, ∀ i ≥ I, i^(3*d-1) ≤ (x i)^d) :
    ∃ C : ℝ, ∀ N : ℕ, 1<N → log (x N) ≤ C +
      (∑ p ∈ Nat.primesLE N, (((range N).filter fun i => p ∣ x i ∧ p^(3*d) ≤ (x i)^(d+1)).card:ℝ) * ((p:ℝ)-1)⁻¹) + log (x N)/log N := by
  obtain ⟨C,cap⟩ := distant_cost dp pos lower
  refine ⟨C+log (x 0),?_⟩
  intro N ng
  have nl : 0<log N := log_pos (by exact_mod_cast ng)
  let w (i : ℕ) := ∑ p ∈ Nat.primesLE N, if p ∣ x i ∧ p^(3*d) ≤ (x i)^(d+1) then ((p:ℝ)-1)⁻¹ else 0
  let row (i : ℕ) := (∑ p ∈ (x i).primeFactors.filter (fun p => (x i)^(d+1) < p^(3*d)), ((p:ℝ)-1)⁻¹)
  let E := log (x N)/((N:ℝ)*log N)
  have one (i : ℕ) (hi : i ∈ range N) :
      log (x (i+1))-log (x i) ≤ w i + row i + E := by
    have h := split_step (pos i) (np i) ng d
    rw [←st,Nat.add_sub_cancel] at h
    have hl := log_le_log (show 0<(x i:ℝ) by have := pos i; positivity)
      (show (x i:ℝ)≤x N by exact_mod_cast mono.monotone (mem_range.mp hi).le)
    have hE : log (x i)/((N:ℝ)*log N) ≤ E := by dsimp only [E]; gcongr
    change log (x (i+1)) ≤ log (x i) + w i + row i + _ at h
    linarith only [h,hE]
  have swap : (∑ i ∈ range N, w i) = (∑ p ∈ Nat.primesLE N, (((range N).filter fun i => p ∣ x i ∧ p^(3*d) ≤ (x i)^(d+1)).card:ℝ) * ((p:ℝ)-1)⁻¹) := by
    unfold w
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    simp only [←sum_filter,sum_const,nsmul_eq_mul]
  have v := sum_le_sum one
  rw [sum_range_sub (fun i => log (x i)),sum_add_distrib,sum_add_distrib,
    sum_const,card_range,nsmul_eq_mul,swap,
    show (N:ℝ)*E=log (x N)/log N by dsimp only [E]; field_simp] at v
  have b : ∑ i ∈ range N, row i ≤ C := cap N
  linarith only [b,v]

/- Remove the first twice-logarithmic allowance at each prime. -/

theorem log_mass {N : ℕ} (np : 0<N) :
    ∑ p ∈ Nat.primesLE N, log p*((p:ℝ)-1)⁻¹ ≤ log N + (log 2+5*log 4) := by
  let k := Nat.log 2 N + 1
  have u : N≤2^k := (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le
  have v : 2^k≤N*2 := by
    unfold k
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ np.ne')
  have sub : Nat.primesLE N ⊆ Nat.primesLE (2^k) := fun p hp => by
    obtain ⟨l,pr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨l.trans u,pr⟩
  apply (sum_le_sum_of_subset_of_nonneg sub ?_).trans
  · apply (sharp_log_mass k).trans
    have h := log_le_log (show 0<((2^k:ℕ):ℝ) by positivity) (show ((2^k:ℕ):ℝ) ≤ N*2 by exact_mod_cast v)
    rw [log_mul (by positivity) (by norm_num)] at h
    linarith
  · intro p hp _
    have pr := (Nat.mem_primesLE.mp hp).2
    exact mul_nonneg pr.log_pos.le (charges pr).1.le

theorem excess_bound (x : ℕ → ℕ) (d : ℕ) {N : ℕ} (np : 0<N) :
    (∑ p ∈ Nat.primesLE N, (((range N).filter fun i => p ∣ x i ∧ p^(3*d) ≤ (x i)^(d+1)).card:ℝ) * ((p:ℝ)-1)⁻¹) ≤
      (∑ p ∈ Nat.primesLE N, max 0 ((((range N).filter fun i => p ∣ x i ∧ p^(3*d) ≤ (x i)^(d+1)).card:ℝ) - 2*Real.log p) * ((p:ℝ)-1)⁻¹) +
      2*(log N + (log 2+5*log 4)) := by
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (log_mass np) (by norm_num : (0:ℝ)≤2)))
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have h := (charges (Nat.mem_primesLE.mp hp).2).1.le
  rw [←mul_assoc,←add_mul]
  exact mul_le_mul_of_nonneg_right ((sub_le_iff_le_add).mp (le_max_right _ _)) h

/- Every exponent below three gives an explicit logarithmic obstruction from excess visits. -/

lemma log_gap {X t C c k : ℝ} (kp : 0<k) (tl : 1<t)
    (low : (3*k-1)*t ≤ k*X) (large : C+3 < (1-c-1/k)*t) :
    C+(2+c)*t+X/t < X := by
  have tp : 0<t := by linarith
  have l : (3-1/k)*t ≤ X := by
    apply (mul_le_mul_iff_right₀ kp).mp
    rw [←mul_assoc,mul_sub,mul_one_div_cancel kp.ne']
    linarith
  have u : (3-1/k)*t-3 ≤ X-X/t := by
    calc
      _ ≤ (3-1/k)*(t-1) := by linarith [one_div_pos.mpr kp]
      _ = ((3-1/k)*t)*(1-1/t) := by field_simp
      _ ≤ X*(1-1/t) := mul_le_mul_of_nonneg_right l (by
        have := (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) tl.le)
        linarith)
      _ = _ := by ring
  linarith only [large,u]

theorem excess_barrier {x : ℕ → ℕ} {d : ℕ} (dp : 0<d)
    (mono : StrictMono x) (pos : ∀ i, 1<x i) (st : ∀ i, x (i+1)+1=σ 1 (x i))
    (np : ∀ i, ¬(x i).Prime)
    (lower : ∀ k : ℕ, 0<k → ∃ I : ℕ, ∀ i ≥ I, i^(3*k-1) ≤ (x i)^k)
    {c : ℝ} (hc : c<1) :
    ∃ T : ℕ, ∀ N ≥ T, c*log N <
      (∑ p ∈ Nat.primesLE N, max 0 ((((range N).filter fun i => p ∣ x i ∧ p^(3*d) ≤ (x i)^(d+1)).card:ℝ) - 2*Real.log p) * ((p:ℝ)-1)⁻¹) := by
  obtain ⟨C,cap⟩ := total_price dp mono pos st np (lower d dp)
  obtain ⟨r,hr⟩ := exists_nat_one_div_lt (show 0<1-c by linarith)
  let k := r+1
  have kp : 0<k := Nat.succ_pos r
  have kpos : 0<(k:ℝ) := by exact_mod_cast kp
  have margin : 0<1-c-1/(k:ℝ) := by simpa [k] using sub_pos.mpr hr
  let K := C+2*(log 2+5*log 4)
  obtain ⟨I,hI⟩ := lower k kp
  obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
      (max 1 ((K+3)/(1-c-1/(k:ℝ)))))
  refine ⟨I+J+2,?_⟩
  intro N hn
  have ng : 1<N := by omega
  have t : max 1 ((K+3)/(1-c-1/(k:ℝ))) < log N := hJ N (by omega)
  obtain ⟨tl,tg⟩ := max_lt_iff.mp t
  have large := (div_lt_iff₀' margin).mp tg
  have v := log_le_log (show 0<(N:ℝ)^(3*k-1) by positivity)
    (show (N:ℝ)^(3*k-1) ≤ (x N:ℝ)^k by exact_mod_cast hI N (by omega))
  rw [log_pow,log_pow,Nat.cast_sub (by omega : 1≤3*k)] at v
  push_cast at v
  have g := log_gap kpos tl v large
  dsimp only [K] at g
  linarith only [g,cap N ng,excess_bound x d (N:=N) (by omega)]

/- The two independent quantitative hypotheses imply the trapped-orbit target. -/

theorem orbit_data {n : ℕ} (hn : 1<n)
    (np : ∀ i : ℕ, ¬((fun m : ℕ => σ 1 m - 1)^[i] n).Prime) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m - 1)^[i] n
    StrictMono x ∧ (∀ i, 1<x i) ∧ (∀ i, x (i+1)+1=σ 1 (x i)) := by
  let x := fun i : ℕ => (fun m : ℕ => σ 1 m - 1)^[i] n
  have st (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have pos (i : ℕ) : 1<x i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [st]; exact ih.trans (grows ih (np i))
  refine ⟨strictMono_nat_of_lt_succ (f:=x) (fun i => ?_),pos,?_⟩
  · rw [st]; exact grows (pos i) (np i)
  intro i
  change x (i+1)+1=σ 1 (x i)
  rw [st,Nat.sub_add_cancel (sigma_pos 1 _ (pos i).ne_zero)]

theorem prime_below {n i : ℕ} (hp : ((fun m : ℕ => σ 1 m - 1)^[i] n).Prime) :
    ∃ j : ℕ, (fun m : ℕ => σ 1 m - 1)^[j] n < j^2 := by
  let f := fun m : ℕ => σ 1 m - 1
  let p := f^[i] n
  have fp : f p = p := by
    change σ 1 p-1=p
    rw [prime_sigma (show p.Prime from hp),Nat.add_sub_cancel]
  refine ⟨p+1+i,?_⟩
  change f^[p+1+i] n < (p+1+i)^2
  rw [Function.iterate_add_apply,Function.iterate_fixed fp]
  exact lt_of_lt_of_le (by omega : p<p+1+i) (Nat.le_self_pow (by decide) _)

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2.H1 := by
  intro h1 h2 n hn
  let x := fun i : ℕ => (fun m : ℕ => σ 1 m - 1)^[i] n
  by_cases hit : ∃ i, (x i).Prime
  · obtain ⟨i,hi⟩ := hit
    exact prime_below (n:=n) (i:=i) hi
  push Not at hit
  obtain ⟨mono,pos,st⟩ := orbit_data (n:=n) (by omega) hit
  have low := lower_growth (x:=x) mono pos st hit (Or.inl h2)
  obtain ⟨d,dp,c,hc,h⟩ := h1 n hn
  obtain ⟨T,t⟩ := excess_barrier dp mono pos st hit low hc
  obtain ⟨N,hn',price⟩ := h T
  exact ((t N hn').not_ge price).elim

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H1_R1

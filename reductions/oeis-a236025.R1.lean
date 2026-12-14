import OMAStatements.S_oeis_a236025

/-!
A collision would give two different solutions of an integer system with the
same k and r. Here r times the square root of k is the common deviation.
The cutoff is supported by two independent exhaustive integer searches.
Only the implication from the three steps to the catalogue statement is
formalised in this file.
-/

namespace OMA.R_oeis_a236025_R1

open OMA.S_oeis_a236025

/-- Extract the common radical class from a collision. Carr and O'Sullivan,
On the Linear Independence of Roots, Theorem 1.1, applies to the four
positive radicals after taking a common multiple of their exponents. -/
def H1 : Prop :=
  ∀ m n : ℕ, 1 < m → m < n → ¬ m.Prime → ¬ n.Prime → delta m = delta n →
    ∃ k r u v : ℕ, 0 < k ∧ 0 < r ∧
      m + 1 = k * (u + r) ^ 2 ∧ n + 1 = k * (v + r) ^ 2 ∧
      (ArithmeticFunction.sigma 1 m) ^ 2 = (k * u ^ 2) ^ m.divisors.card ∧
      (ArithmeticFunction.sigma 1 n) ^ 2 = (k * v ^ 2) ^ n.divisors.card

/-- The finite integer certificate. It includes every representation by
positive k, including k with a square factor, since k*r^2 is invariant. -/
def H2 : Prop :=
  ∀ k r u n : ℕ, 0 < k → 0 < r → 1 < n → ¬ n.Prime → n ≤ 100000000 →
    n + 1 = k * (u + r) ^ 2 →
    (ArithmeticFunction.sigma 1 n) ^ 2 = (k * u ^ 2) ^ n.divisors.card →
    n = 311903 ∧ k * r ^ 2 = 306456

/-- Elementary estimates on the divisor count and divisor sum. -/
theorem divisor_bounds (n : ℕ) (hn : 1 < n) (hnp : ¬ n.Prime) :
    3 ≤ n.divisors.card ∧ ArithmeticFunction.sigma 1 n ≤ n * n.divisors.card := by
  obtain ⟨m, hmd, hm1, hmn⟩ := Nat.exists_dvd_of_not_prime (by omega : 2 ≤ n) hnp
  have hn0 : n ≠ 0 := by omega
  have h1n : (1 : ℕ) ≠ n := by omega
  have hs : ({1, m, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.one_mem_divisors.mpr hn0
    · exact Nat.mem_divisors.mpr ⟨hmd, hn0⟩
    · exact Nat.mem_divisors_self _ hn0
  constructor
  · calc
      3 = ({1, m, n} : Finset ℕ).card :=
        (Finset.card_triple_eq_three_iff.mpr ⟨hm1.symm, h1n, hmn⟩).symm
      _ ≤ n.divisors.card := Finset.card_le_card hs
  · rw [ArithmeticFunction.sigma_one_apply]
    calc
      (∑ d ∈ n.divisors, d) ≤ ∑ _d ∈ n.divisors, n :=
        Finset.sum_le_sum fun d hd => Nat.divisor_le hd
      _ = n * n.divisors.card := by simp [Nat.mul_comm]

theorem candidate_bound (k r u n t w : ℕ)
    (ht : 3 ≤ t) (hw : w ≤ n * t)
    (hn : n + 1 = k * (u + r) ^ 2) (hs : w ^ 2 = (k * u ^ 2) ^ t) :
    n ≤ 4 * (k * r ^ 2) + 6561 := by
  by_contra! large
  have hr : r ≤ u := by
    by_contra! h
    have hsum : u + r ≤ r + r := by omega
    have bound : n + 1 ≤ 4 * (k * r ^ 2) := calc
      n + 1 = k * (u + r) ^ 2 := hn
      _ ≤ k * (r + r) ^ 2 := by gcongr <;> omega
      _ = _ := by ring
    omega
  let y := k * u ^ 2
  have hsum : u + r ≤ u + u := by omega
  have hny : n + 1 ≤ 4 * y := calc
    n + 1 = k * (u + r) ^ 2 := hn
    _ ≤ k * (u + u) ^ 2 := by gcongr <;> omega
    _ = 4 * y := by dsimp [y]; ring
  have hy : 144 < y := by omega
  have hy4 : 4 ≤ y := by omega
  have yn : n ≤ 4 * y := by omega
  have base : (n * 3) ^ 2 < y ^ 3 := calc
    (n * 3) ^ 2 ≤ ((4 * y) * 3) ^ 2 := by gcongr <;> omega
    _ = 144 * y ^ 2 := by ring
    _ < y * y ^ 2 := Nat.mul_lt_mul_of_pos_right hy (by positivity)
    _ = y ^ 3 := by ring
  have grow : ∀ j : ℕ, (n * (j + 3)) ^ 2 < y ^ (j + 3) := by
    intro j
    induction j with
    | zero => simpa using base
    | succ j ih =>
      have js : j.succ + 3 ≤ 2 * (j + 3) := by omega
      calc
        (n * (j.succ + 3)) ^ 2 ≤ (n * (2 * (j + 3))) ^ 2 := by gcongr <;> omega
        _ = 4 * (n * (j + 3)) ^ 2 := by ring
        _ < 4 * y ^ (j + 3) := by omega
        _ ≤ y * y ^ (j + 3) := by gcongr <;> omega
        _ = y ^ (j.succ + 3) := by rw [show j.succ + 3 = (j + 3) + 1 by omega]; ring
  have last := grow (t - 3)
  rw [show t - 3 + 3 = t by omega] at last
  have low : w ^ 2 ≤ (n * t) ^ 2 := by gcongr <;> omega
  change w ^ 2 = y ^ t at hs
  omega

/-- The remaining integer question, with both inputs above the cutoff. -/
def H3 : Prop :=
  ∀ k r u v m n : ℕ, 0 < k → 0 < r → 100000000 < m → m < n →
    ¬ m.Prime → ¬ n.Prime →
    m + 1 = k * (u + r) ^ 2 → n + 1 = k * (v + r) ^ 2 →
    (ArithmeticFunction.sigma 1 m) ^ 2 = (k * u ^ 2) ^ m.divisors.card →
    (ArithmeticFunction.sigma 1 n) ^ 2 = (k * v ^ 2) ^ n.divisors.card → False

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a236025.main := by
  intro extract hfinite tail
  have separate : ∀ m n : ℕ, 1 < m → m < n → ¬ m.Prime → ¬ n.Prime →
      delta m ≠ delta n := by
    intro m n hm hlt hmp hnp he
    have hn : 1 < n := by omega
    obtain ⟨k, r, u, v, hk, hr, em, en, sm, sn⟩ := extract m n hm hlt hmp hnp he
    by_cases small : m ≤ 100000000
    · obtain ⟨hmval, hgap⟩ := hfinite k r u m hk hr hm hmp small em sm
      obtain ⟨ht, hw⟩ := divisor_bounds n hn hnp
      have bound := candidate_bound k r v n n.divisors.card (ArithmeticFunction.sigma 1 n) ht hw en sn
      rw [hgap] at bound
      have nsmall : n ≤ 100000000 := by omega
      obtain ⟨hnval, _⟩ := hfinite k r v n hk hr hn hnp nsmall en sn
      omega
    · exact tail k r u v m n hk hr (by omega) hlt hmp hnp em en sm sn
  intro m n hm hmp hn hnp he
  rcases lt_trichotomy m n with h | h | h
  · exact (separate m n hm h hmp hnp he).elim
  · exact h
  · exact (separate n m hn h hnp hmp he.symm).elim

end OMA.R_oeis_a236025_R1

/-
Earlier desk notes had already identified the radical-class condition and the
exceptional input through five million. This file extends that search and
gives a uniform bound for a possible partner.

Computational theorem for A236025 (30 November 2026).

If m and n are different composite numbers with the same delta, then both
exceed 100000000. No square and no twice-an-odd-prime can be in such a pair.

Write A = sqrt(n+1), B = sigma(n)^(1/t), t = tau(n). For each divisor d,
d+n/d <= n+1 follows from (d-1)(n/d-1) >= 0. Summing gives
2 sigma(n) <= t(n+1). Since n >= 4 and t >= 3,
A^(t-2) > 2^(t-2) >= t/2. Consequently A > B.

Suppose the deviations at distinct m,n coincide. Group the four radicals
in A_m+B_n=A_n+B_m by rational proportionality. Representatives of the
distinct groups are linearly independent over Q by Carr and O'Sullivan,
On the Linear Independence of Roots, Theorem 1.1, arXiv:math/0703522.
Indeed each is positive and has a positive integer power in Q. Each class
must occur on both sides. If there are two classes, the singleton on each
side of each class must match. This would give m=n or A_m=B_m. Thus there
is only one class. In particular B_n^2 is a rational algebraic integer,
hence an integer y, and (n+1)y is an integer square. The same holds at m.
Write n+1=k w^2 and y=k u^2 with k squarefree. Then delta(n)=(w-u)sqrt(k).
Equality of deviations forces the same k and the same positive gap w-u.

When n is square, t is odd and B=(B^2)^((t+1)/2)/sigma(n) is rational.
So A would be rational, impossible between consecutive integer squares.
When n=2q with q an odd prime, t=4 gives 3(q+1)=sigma(n)=k^2 u^4.
Here k divides gcd(2q+1,3(q+1)), which divides 3. As n+1 is 3 mod 4,
k=3. The first equation 3 | 2q+1 gives q=1 mod 3, whereas 9 | 3(q+1)
gives q=2 mod 3.

For nonsquares, t is even. Test sigma(n)=y^(t/2) in integers and then
whether (n+1)y is square. Exactly one of the 94238544 composites in
[2,100000000] passes: n=311903, t=8, sigma=331776, y=24,
n+1=6*228^2, y=6*2^2, delta(n)^2=306456. Its putative partner also
satisfies the bound in candidate_bound below, hence is at most 1232385,
within the screened range. Thus this one candidate has no partner anywhere.

Reproducible JavaScript for the finite calculation follows. Start at 1.
The bound on sigma is from sigma(n)/n <= sum(1/d, d=1..n) and grouping
into powers of two. Each arithmetic comparison here is exact for this
cutoff. Square-root candidates are tested again by integer multiplication.
Run in Node.js and allow the scan to finish.

function scan(limit,lo=1,hi=limit) {
  const ceilSigma=limit*(2+Math.floor(Math.log2(limit)));
  const powers=new Map();
  for(let exponent=3;2**exponent<=ceilSigma;exponent++){
    const table=new Map();
    for(let y=2; ;y++){
      let product=1;
      for(let j=0;j<exponent && product<=ceilSigma;j++) product*=y;
      if(product>ceilSigma)break;
      table.set(product,y);
    }
    powers.set(exponent,table);
  }
  const primes=[];
  for(let p=2;p*p<=limit;p++){
    if(!primes.some(q=>q*q<=p && p%q===0))primes.push(p);
  }
  const size=200000;
  const remaining=new Uint32Array(size), sums=new Float64Array(size), counts=new Uint16Array(size);
  const candidates=[];
  let compositeCount=0;
  for(let start=lo;start<=hi;start+=size){
    const end=Math.min(hi,start+size-1), length=end-start+1;
    for(let i=0;i<length;i++){remaining[i]=start+i;sums[i]=1;counts[i]=1;}
    for(const p of primes){
      if(p*p>end)break;
      for(let idx=(p-start%p)%p;idx<length;idx+=p){
        let val=remaining[idx], sum=1, count=1;
        while(val%p===0){val/=p;sum=sum*p+1;count++;}
        remaining[idx]=val;sums[idx]*=sum;counts[idx]*=count;
      }
    }
    for(let i=0;i<length;i++){
      let sigma=sums[i],tau=counts[i];const n=start+i;
      if(remaining[i]>1){sigma*=remaining[i]+1;tau*=2;}
      if(tau<3)continue;
      compositeCount++;
      if(tau%2)continue;
      const exponent=tau/2;
      let y;
      if(exponent===2){y=Math.floor(Math.sqrt(sigma));if(y*y!==sigma)continue;}
      else {y=powers.get(exponent)?.get(sigma);if(y===undefined)continue;}
      const prod=(n+1)*y;
      if(!Number.isSafeInteger(prod))throw Error('integer range');
      const z=Math.floor(Math.sqrt(prod));
      if(z*z===prod)candidates.push({n,sigma,tau,y,deltaSquared:n+1+y-2*z});
    }
  }
  return {lo,hi,compositeCount,candidates};
}
console.log(scan(100000000));
-/


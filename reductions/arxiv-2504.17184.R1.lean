import OMAStatements.S_arxiv_2504_17184
/-!
# Nonexistence of spherical m-stiff configurations

A nonempty finite set on the unit sphere in Euclidean dimension D is m-stiff if it lies on at most m parallel hyperplanes and its average agrees with surface measure for every polynomial of degree at most 2m−1. We prove that such a configuration cannot exist for D ≥ 3 and m ≥ 6. This settles the nonexistence assertion in Conjecture 7.1 of Eiichi Bannai, Hirotake Kurihara and Hiroshi Nozaki. Their Theorem 6.1 covers orders 6 through 10. The argument below treats every higher order in every dimension. [Original paper](https://arxiv.org/abs/2504.17184)

The proof uses one prime for each order. A projected configuration would give a polynomial with rational roots. At that prime either a divisibility condition fails, or a differential identity prevents its reduction from splitting. The prime and both tests are independent of the ambient dimension.

## From a spherical design to rational roots

Let the ambient Euclidean dimension be D ≥ 3, m = 2n+e, e ∈ {0,1}, c=e+1/2 and h=D+2n−2+2e. Define

    S_H(T) = Σ_{r=0}^n (-1)^r binom(n,r) ((H/2)_r/(c)_r) T^(n-r).

Here (a)_r is the rising factorial, with (a)_0=1. A stiff configuration requires S_h to split over Q. Indeed, by Borodachov’s [Theorem 6.8](https://doi.org/10.1007/s00010-024-01036-6), as stated in Theorem 3.1 of Bannai–Kurihara–Nozaki, and the proof of their Lemma 2.1, the weights are rational, and the weights are strictly ordered on distinct absolute node values. Thus Galois conjugation preserves the square of each node. The reciprocal squares of the n positive Gegenbauer nodes are the roots of S_h. The coefficients follow either from §3 with its parameter equal to D−2 or by dividing C_m^((D−2)/2)(x)/x^e by its constant term and reversing the polynomial in x². The coefficient of x^{2r} after normalization is (-1)^r binom(n,r) ((D−2)/2+n+e)_r/(c)_r.

**Reflection identity.** S_h(1−T)=(-1)^n S_(2c−h)(T). Expand S_h(1+T). Its coefficient of T^(n-r) is binom(n,r) times the sum of (-1)^l binom(r,l) (h/2)_l/(c)_l over 0≤l≤r, equal to (c−h/2)_r/(c)_r by finite Chu–Vandermonde. An elementary proof of this last identity uses Pascal's recurrence: the sum F_r(a,c) satisfies F_{r+1}(a,c)=F_r(a,c)−(a/c)F_r(a+1,c+1), starting at 1. Substitution of (c−a)_r/(c)_r verifies it.

**Local lemma.** Take a prime p>2n+2e−1 and H∈{h,2c−h}. Suppose p divides H+2(n−j) for 1≤j≤n, and put a=v_p(H+2(n−j)). This quantity is finite and positive. For H=h the integer is D+2m−2−2j>0. For H=2c−h it is 3−D−2j<0. Exactly one numerator factor H+2i, 0≤i<n, is divisible by p; all binomial coefficients and odd denominator factors are units (here n≥3). In ascending degrees, the coefficients of S_H have valuation a for powers 0 through j−1, and valuation 0 for powers j through n. A split S_H has p-integral rational roots by monicity. Its reduction has 0 with multiplicity precisely j, so exactly j of these roots have positive valuation.

For any such root t, let v=v_p(t)>0. The constant term of S_H(t) has valuation a and its term in degree j has valuation jv. Terms in degrees 1,...,j−1 have valuation strictly above a; terms above degree j have valuation strictly above jv. By cancellation a=jv. Hence all j roots have the same valuation v=a/j. Reduce p^{-a}S_H(p^v Y) modulo p. It has just the two terms A Y^j+B with A,B nonzero. Its factorization is a nonzero constant times the product of the j linear factors Y−t_i/p^v modulo p: the other n−j roots are units and their rescaled factors reduce to nonzero constants. Thus the binomial splits over F_p. Because j<p it has j distinct nonzero roots. After division by any one of its roots the normalized roots give all j roots of unity in F_p^×, so j divides p−1. This proof requires no Newton-polygon black box.

**Finite certificate for a degree.** For each h_0∈F_p eliminate the residue if the displayed S_(h_0) fails to split over F_p, or if for some j∈{2,...,n} with j not dividing p−1 one has h_0=−2(n−j) or h_0=2c+2(n−j) in F_p. If all residues are eliminated then every D≥3 is excluded. Code local.py implements this exact test by synthetic division with multiplicity. It uses only the Python standard library. The certificate is unconditional and uses no elliptic curve tables, rank bounds or heuristics.

## Prime choice and the two branches

Write m=2n+e, e=0 or 1. Let p>2n+2e−1 be prime, and let

    N=(p−1)/2−e,       k=N−n.

Assume k≥1 and n>2k+3. All subsequent polynomial calculations take place in F_p, or over its algebraic closure. Let i be the integer in [0,p−1] congruent to −h/2, where h=D+2n−2+2e. Since c=e+1/2 equals −N in F_p, coefficients of f=S_h mod p have the binomial form

    [X^(n-r)] f = (−1)^r binom(i,r) binom(n,r)/binom(N,r).

Set P(X)=Σ_{r=0}^N (−1)^r binom(i,r) X^(N-r). Write (a)_↓k=a(a−1)⋯(a−k+1). Then f=P^(k)/(N)_↓k, by differentiating each monomial. Here ^(k) denotes the kth formal derivative. All denominators are nonzero since 0≤k<N<p.

For i≤N, the two possible indices in the local lemma are i and N−i because 2c−h=−2(N−i) mod p. Hence both positive integers in

    j0=max(n−i,0),       j1=max(i−k,0)

must divide p−1 if the original polynomial splits over the rationals. When j=1 this holds automatically. On this range n−k≤j0+j1≤n. In particular the branch is impossible if

    21(n−k)>10(p−1).

To see this, set M=p−1. We have j0+j1≤n<M/2. Any positive divisor of M strictly below M/2 has the form M/a for a≥3. Two such divisors of sum below M/2 have sum at most 10M/21. Indeed with 3≤a≤b, if a=3 one needs b≥7; if a=4 one needs b≥5; and otherwise the sum is at most 2M/5. One positive divisor alone is at most M/3. This contradicts the inequality. For smaller m, finite.py can instead test every i≤N for this same pair of divisibilities. This costs no searches over ambient dimensions.

## The case i>N

All polynomials in this section have coefficients in the prime field. Write σ=X(X−1), L=NX+i−N, and let P be the truncated binomial defined above. Comparing coefficients using (r+1) binom(i,r+1)=(i−r) binom(i,r) gives

    σP′−LP=C₀,     C₀=(N−i)(−1)^N binom(i,N) ≠ 0.

Indeed, writing bᵣ=(−1)^r binom(i,r), the coefficient of X^(N−r) from the two neighboring terms is (r−i)bᵣ−(r+1)bᵣ₊₁, which vanishes for 0≤r<N. The remaining constant is (N−i)b_N. Nonvanishing follows from N<i<p.

Write gⱼ=P^(j), with g₀=P. Set R₀=1 and define

    Rⱼ₊₁=σRⱼ′+(L−jσ′)Rⱼ,         aⱼ=(j+1)(N−j).

The leading coefficient of Rⱼ is (N)_↓j and its degree is j for 0≤j≤N. Indeed the next leading coefficient is the current one times j+N−2j=N−j. Also Rⱼ₊₁′=aⱼRⱼ. For j=0 this says L′=N. In the inductive step differentiate the recurrence and substitute Rⱼ′=aⱼ₋₁Rⱼ₋₁. The result is aⱼ₋₁Rⱼ+(N−2j)Rⱼ=aⱼRⱼ, since σ″=2.

Differentiating the equation for P exactly j+1 times gives

    σgⱼ₊₂=(L−(j+1)σ′)gⱼ₊₁+aⱼgⱼ.

Consequently Eⱼ=σRⱼgⱼ₊₁−Rⱼ₊₁gⱼ satisfies E₀=C₀ and Eⱼ₊₁=−aⱼEⱼ. To see the recurrence, substitute the displayed equation and the definition of Rⱼ₊₂, then replace Rⱼ₊₁′ by aⱼRⱼ. The constant Eₖ is nonzero since every factor aⱼ with 0≤j<k<N is nonzero.

Put f=gₖ, A=σRₖ, B=Rₖ₊₁ and C=Eₖ. Then

    Af′−Bf=C≠0,       deg f=n,       deg A=k+2,       deg B=k+1.

Here f is the polynomial from the two-branch test multiplied by the nonzero scalar (N)_↓k. Let R=Rₖ. This polynomial has positive degree k and divides both A and A′−B, since A′−B=((k+1)σ′−L)R.

Suppose f splits. The constant identity makes f coprime to f′, hence f divides T=X^p−X. Write T=fG. Differentiating gives f′G≡−1 modulo f, whereas Af′≡C modulo f. Thus CG≡−A modulo f and

    CT=Q f²−A f

for a polynomial Q. Since deg A<n and 2n<p, Q has degree p−2n=2k+2e+1≤2k+3<n. Differentiate the last equality, multiply by A, substitute Af′=Bf+C and cancel f. This gives

    (A Q′+2BQ) f + (2C Q−A(B+A′))=0.

The second term has degree at most 2k+3<n. It follows that 2C Q=A(B+A′) and A Q′+2BQ=0. Differentiating the first identity and substituting in the second gives, after cancellation of A,

    (2B+A′)(B+A′)+A(B′+A″)=0.

Reducing modulo R and using A′≡B shows R divides 6B². But −Bf≡C modulo R, so R divides 6C². A positive-degree polynomial cannot divide this nonzero constant in characteristic p>3. This excludes every i>N.


## All degrees

For m≥396741 use Proposition 6.8 of Pierre Dusart, *Estimates of Some Functions Over Primes without R.H.*, p. 8 ([paper](https://arxiv.org/pdf/1002.0442)). Taking x=m+3, there exists x<p≤x(1+1/(25 log² x))<101x/100. Consequently k≥1, and p−1<42m/41. The latter is exactly 21(n−k)>10(p−1). Also n>2k+3 since 2p<3m+e−4 in this range. Both branches therefore give a contradiction.

For 11≤m≤396740 a standard sieve of Eratosthenes, followed by the two branch tests above, or the direct modular test above, covers every degree. Running python finite.py yields 396516 cases settled by the interval inequality, 198 by the exact divisor test (largest m=1327), and 16 by direct finite-field evaluation. The final 16 (m,p) witnesses are

    (11,19) (12,29) (13,23) (14,23) (15,53) (16,23) (21,29) (22,29)
    (23,29) (25,43) (27,41) (28,41) (29,41) (30,41) (31,37) (32,41).

Thus the direct computation checks finitely many polynomials of degree at most 16 over fields of order at most 53. No elliptic curves or global rational-point computations enter the proof for m≥11.
-/

open Polynomial
open OMA.S_arxiv_2504_17184
namespace OMA.R_arxiv_2504_17184_R1

/-- An ordinary root of A at which B and A' agree and are nonzero detects
the obstruction used in the finite-field differential argument. -/
theorem pole_obstruction {K L : Type*} [Field K] [Field L] [Algebra K L]
    (A B : K[X]) (z : L) (hz : aeval z A = 0)
    (hb : aeval z B = aeval z (derivative A))
    (hn : aeval z (derivative A) ≠ 0) (hsix : (6 : L) ≠ 0) :
    ¬ A ∣ (2*B + derivative A)*(B + derivative A) := by
  rintro ⟨q,he⟩
  have ev := congrArg (aeval z : K[X] →ₐ[K] L) he
  simp only [map_mul, map_add, map_ofNat, hz, zero_mul, hb] at ev
  apply (mul_ne_zero hsix (pow_ne_zero 2 hn))
  linear_combination ev

/-- A polynomial satisfying A f' − B f = c cannot divide T with derivative
−1 under these degree and pole conditions. This is the nondegenerate case of
the prime obstruction for stiffness. -/
theorem no_factor {K : Type*} [Field K] (f A B T : K[X]) (c : K)
    (hf : f ≠ 0) (hc : c ≠ 0) (ha : A ≠ 0)
    (ht : T ≠ 0) (dt : derivative T = -1)
    (bound : T.natDegree < 3*f.natDegree)
    (small : A.natDegree + B.natDegree < f.natDegree)
    (bsmall : (derivative A).natDegree ≤ B.natDegree)
    (ode : A*derivative f - B*f = C c)
    (obstruction : ¬ A ∣ (2*B + derivative A)*(B + derivative A)) :
    ¬ f ∣ T := by
  rintro ⟨g,hg⟩
  have gn : g ≠ 0 := fun e => ht (by simp [hg,e])
  have dg : derivative f*g + f*derivative g = -1 := by
    simpa [hg,derivative_mul,add_comm,mul_comm] using dt
  let Q := -(B*g + A*derivative g)
  have rel : C c*g + A = f*Q := by
    dsimp [Q]
    linear_combination -g*ode + A*dg
  have second : C c*T = Q*f^2 - A*f := by
    rw [hg]
    linear_combination f*rel
  have dsecond := congrArg derivative second
  simp only [derivative_mul,derivative_sub,derivative_C,zero_mul,zero_add,dt,
    derivative_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one, map_ofNat] at dsecond
  have eqn : f*((A*derivative Q + 2*B*Q)*f + (2*C c*Q-A*(B+derivative A))) = 0 := by
    linear_combination -A*dsecond - (2*Q*f-A)*ode
  have e := (mul_eq_zero.mp eqn).resolve_left hf
  let rem := 2*C c*Q-A*(B+derivative A)
  have remdv : f ∣ rem := by
    refine ⟨-(A*derivative Q+2*B*Q), ?_⟩
    dsimp [rem]
    linear_combination e
  have dq : Q.natDegree < f.natDegree := by
    by_cases hq : Q=0
    · simp [hq]; omega
    have bd := natDegree_add_le (C c*g) A
    rw [rel,natDegree_mul hf hq,natDegree_C_mul hc] at bd
    have tt : T.natDegree = f.natDegree + g.natDegree := by rw [hg,natDegree_mul hf gn]
    omega
  have db : (A*(B+derivative A)).natDegree < f.natDegree := by
    have s1 := natDegree_mul_le (p:=A) (q:=B+derivative A)
    have s2 := natDegree_add_le B (derivative A)
    omega
  have dr : rem.natDegree < f.natDegree := by
    have s := natDegree_sub_le (2*C c*Q) (A*(B+derivative A))
    have t := natDegree_mul_le (p:=2*C c) (q:=Q)
    have zero : (2 * C c : K[X]) = C (2*c) := by rw [map_mul,map_ofNat]
    have u : (2*C c).natDegree=0 := by rw [zero,natDegree_C]
    dsimp [rem]
    omega
  have r0 : rem=0 := by
    by_contra ne
    exact (Nat.not_le_of_gt dr) (natDegree_le_of_dvd remdv ne)
  have h0 : 2*C c*Q=A*(B+derivative A) := sub_eq_zero.mp r0
  have h1 : A*derivative Q+2*B*Q=0 := by
    change (A*derivative Q+2*B*Q)*f+rem=0 at e
    rw [r0, add_zero] at e
    exact (mul_eq_zero.mp e).resolve_right hf
  have der := congrArg derivative h0
  simp only [derivative_mul,derivative_C,derivative_ofNat,zero_mul,zero_add,
    derivative_add] at der
  have last : A*((2*B+derivative A)*(B+derivative A) +
      A*(derivative B+derivative (derivative A)))=0 := by
    linear_combination 2*C c*h1 - A*der - 2*B*h0
  apply obstruction
  refine ⟨-(derivative B+derivative (derivative A)), ?_⟩
  linear_combination (mul_eq_zero.mp last).resolve_left ha

theorem frobenius_no_split {p : ℕ} [Fact p.Prime] (f A B : (ZMod p)[X]) (c : ZMod p)
    (hf : f ≠ 0) (hc : c ≠ 0) (ha : A ≠ 0)
    (bound : p < 3*f.natDegree)
    (small : A.natDegree+B.natDegree < f.natDegree)
    (bsmall : (derivative A).natDegree ≤ B.natDegree)
    (ode : A*derivative f - B*f = C c)
    (obs : ¬ A ∣ (2*B+derivative A)*(B+derivative A)) : ¬ f.Splits := by
  classical
  let T : (ZMod p)[X] := X^p-X
  have hp : p.Prime := Fact.out
  have tn : T ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ hp.one_lt
  have td : T.natDegree=p := FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.one_lt
  have dt : derivative T = -1 := by
    simp [T,derivative_X_pow]
  have cop : IsCoprime f (derivative f) := by
    refine ⟨-(C c⁻¹)*B,C c⁻¹*A, ?_⟩
    calc
      _ = C c⁻¹*(A*derivative f-B*f) := by ring
      _ = 1 := by rw [ode,← C_mul,inv_mul_cancel₀ hc,map_one]
  intro sf
  apply no_factor f A B T c hf hc ha tn dt (by simpa only [td] using bound) small bsmall ode obs
  apply (sf.dvd_iff_roots_le_roots hf tn).mpr
  apply (Multiset.le_iff_subset (nodup_roots ((separable_def _).mpr cop))).mpr
  intro x _
  have hh := FiniteField.roots_X_pow_card_sub_X (K := ZMod p)
  simp only [ZMod.card] at hh
  change x ∈ (X^p-X : (ZMod p)[X]).roots
  rw [hh]
  exact Finset.mem_univ x




/-- A divisor of M either meets a multiple exactly or leaves at least one divisor of room. -/
theorem next_multiple {M x k : ℕ} (hx : x ∣ M) (h : k * x < M) :
    (k + 1) * x ≤ M := by
  obtain ⟨a, rfl⟩ := hx
  have hka : k < a := by
    by_contra! hka
    exact (Nat.not_le_of_lt h) (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right x hka)
  simpa [Nat.mul_comm] using Nat.mul_le_mul_right x hka

private theorem gap_ordered {M x y : ℕ} (hxy : y ≤ x)
    (hx : x = 0 ∨ x ∣ M) (hy : y = 0 ∨ y ∣ M)
    (h : 2 * (x + y) < M) : 21 * (x + y) ≤ 10 * M := by
  rcases hx with rfl | hx
  · omega
  have h3 : 3*x ≤ M := next_multiple hx (by omega : 2*x < M)
  rcases hy with rfl | hy
  · omega
  by_cases h3eq : 3*x = M
  · have h7 : 7*y ≤ M := next_multiple hy (by omega : 6*y < M)
    omega
  have h4 : 4*x ≤ M := next_multiple hx (by omega : 3*x < M)
  by_cases h4eq : 4*x = M
  · have h5 : 5*y ≤ M := next_multiple hy (by omega : 4*y < M)
    omega
  have h5 : 5*x ≤ M := next_multiple hx (by omega : 4*x < M)
  omega

/-- Zero or positive divisors of M whose sum is strictly below M/2 have sum at most 10M/21. -/
theorem divisor_sum_gap {M x y : ℕ}
    (hx : x = 0 ∨ x ∣ M) (hy : y = 0 ∨ y ∣ M)
    (h : 2 * (x + y) < M) : 21 * (x + y) ≤ 10 * M := by
  rcases le_total y x with hxy | hyx
  · exact gap_ordered hxy hx hy h
  · simpa [Nat.add_comm] using gap_ordered hyx hy hx (by simpa [Nat.add_comm] using h)

/-- The local divisibilities cannot hold simultaneously on the singular branch. -/
theorem no_divisor_pair {p n k i : ℕ} (hk : 1 ≤ k) (hp : 2*n < p-1)
    (hi : i ≤ n+k) (hgap : 10*(p-1) < 21*(n-k))
    (h0 : n-i = 0 ∨ n-i ∣ p-1) (h1 : i-k = 0 ∨ i-k ∣ p-1) : False := by
  have hu : (n-i)+(i-k) ≤ n := by omega
  have hl : n-k ≤ (n-i)+(i-k) := by omega
  have hb := divisor_sum_gap h0 h1 (by omega)
  omega


theorem divisor_pole_obstruction {F : Type*} [Field F] (A B R f g : F[X]) (c : F) (hc : c ≠ 0)
    (h6 : (6:F) ≠ 0) (hr : R.natDegree ≠ 0) (hRA : R ∣ A) (hRB : R ∣ derivative A-B)
    (ode : A*g-B*f = C c) : ¬ A ∣ (2*B+derivative A)*(B+derivative A) := by
  obtain ⟨s,hs⟩ := hRA
  obtain ⟨v,hv⟩ := hRB
  rintro ⟨u,hu⟩
  have dA : derivative A = B + R*v := by linear_combination hv
  rw [dA,hs] at hu
  have rel : 6*B^2 = R*(s*u-5*B*v-R*v^2) := by linear_combination hu
  have divis : R ∣ C (6*c^2) := by
    refine ⟨6*R*(s*g)^2-12*s*g*B*f+(s*u-5*B*v-R*v^2)*f^2, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← ode, hs]
    linear_combination (f^2)*rel
  have hd := natDegree_le_of_dvd divis (C_ne_zero.mpr (mul_ne_zero h6 (pow_ne_zero 2 hc)))
  rw [natDegree_C] at hd
  exact hr (Nat.eq_zero_of_le_zero hd)
/-- The small orders, proved in Theorem 6.1 of Bannai, Kurihara and Nozaki. -/
def H1 : Prop := ∀ d m : ℕ, 3 ≤ d → 6 ≤ m → m ≤ 10 →
  ¬ ∃ pts : Finset (EuclideanSpace ℝ (Fin d)), IsStiff d m pts

/-- A stiff configuration gives a split reciprocal-node polynomial and the
two local divisibility conditions for its ordinary and reflected parameters. -/
def H2 : Prop := ∀ d m : ℕ, 3 ≤ d → 11 ≤ m →
  (∃ pts : Finset (EuclideanSpace ℝ (Fin d)), IsStiff d m pts) →
  ∀ p : ℕ, p.Prime → 2*(m/2)+2*(m%2)-1 < p →
  let n := m/2
  let N := (p-1)/2-m%2
  let k := N-n
  let f : ℕ → (ZMod p)[X] := fun (i : ℕ) => ∑ r ∈ Finset.range (n+1),
      C ((-1 : ZMod p)^r * (n.choose r : ZMod p) * (i.choose r : ZMod p) *
        (N.choose r : ZMod p)^(p-2)) * X^(n-r)
  ∃ i : ℕ, i < p ∧ (f i).Splits ∧
    ∀ j : ℕ, 2 ≤ j → j ≤ n → (i+j=n ∨ i=k+j) → j ∣ p-1

/-- A prime certificate depends only on the order. The two alternatives allow
a short-interval prime or a direct finite-field certificate for a small order. -/
def H3 : Prop := ∀ m : ℕ, 11 ≤ m →
  let n := m/2
  ∃ p : ℕ, p.Prime ∧ 3 < p ∧ 2*n+2*(m%2)-1 < p ∧
    let N := (p-1)/2-m%2
    let k := N-n
    let f : ℕ → (ZMod p)[X] := fun (i : ℕ) => ∑ r ∈ Finset.range (n+1),
      C ((-1 : ZMod p)^r * (n.choose r : ZMod p) * (i.choose r : ZMod p) *
        (N.choose r : ZMod p)^(p-2)) * X^(n-r)
    (1 ≤ k ∧ 2*n < p-1 ∧ 2*k+3 < n ∧ p < 3*n ∧
      (10*(p-1) < 21*(n-k) ∨ ∀ i : ℕ, i ≤ N → ∃ j : ℕ, 2 ≤ j ∧ j ≤ n ∧ (i+j=n ∨ i=k+j) ∧ ¬ j ∣ p-1)) ∨
    (∀ i : ℕ, i < p → ¬ (f i).Splits ∨ ∃ j : ℕ, 2 ≤ j ∧ j ≤ n ∧ (i+j=n ∨ i=k+j) ∧ ¬ j ∣ p-1)

/-- Polynomial data from the differentiated truncated binomial at a
nonsingular parameter. All sizes and identities are over a finite field. -/
def H4 : Prop := ∀ m p : ℕ, 11 ≤ m → p.Prime → 3 < p →
  let n := m/2
  let N := (p-1)/2-m%2
  let k := N-n
  let f : ℕ → (ZMod p)[X] := fun (i : ℕ) => ∑ r ∈ Finset.range (n+1),
      C ((-1 : ZMod p)^r * (n.choose r : ZMod p) * (i.choose r : ZMod p) *
        (N.choose r : ZMod p)^(p-2)) * X^(n-r)
  1 ≤ k → 2*k+3 < n → ∀ i : ℕ, N < i → i < p →
    ∃ (A B R : (ZMod p)[X]) (c : ZMod p),
      c ≠ 0 ∧ A ≠ 0 ∧ (f i).natDegree=n ∧ A.natDegree+B.natDegree < n ∧
      (derivative A).natDegree ≤ B.natDegree ∧ A*derivative (f i)-B*(f i)=C c ∧
      R.natDegree ≠ 0 ∧ R ∣ A ∧ R ∣ derivative A-B

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2504_17184.main := by
  classical
  intro low geometry prime construct d m hd hm ex
  by_cases young : m ≤ 10
  · exact low d m hd hm young ex
  have large : 11 ≤ m := by omega
  let n := m/2
  obtain ⟨p,hp,hp3,cut,cert⟩ := prime m large
  let N := (p-1)/2-m%2
  let k := N-n
  let f : ℕ → (ZMod p)[X] := fun (i : ℕ) => ∑ r ∈ Finset.range (n+1),
      C ((-1 : ZMod p)^r * (n.choose r : ZMod p) * (i.choose r : ZMod p) *
        (N.choose r : ZMod p)^(p-2)) * X^(n-r)
  obtain ⟨i,hip,split,faces⟩ := geometry d m hd large ex p hp cut
  change (f i).Splits at split
  change ∀ j, 2 ≤ j → j ≤ n → (i+j=n ∨ i=k+j) → j ∣ p-1 at faces
  have clear (h : ∃ j : ℕ, 2 ≤ j ∧ j ≤ n ∧ (i+j=n ∨ i=k+j) ∧ ¬ j ∣ p-1) : False := by
    obtain ⟨j,hj,jn,atface,nd⟩ := h
    exact nd (faces j hj jn atface)
  rcases cert with ⟨hk,half,wide,cube,lo⟩ | direct
  · change 1 ≤ k at hk
    change 2*k+3 < n at wide
    change p < 3*n at cube
    by_cases loIndex : i ≤ N
    · rcases lo with gap | test
      · change 10*(p-1) < 21*(n-k) at gap
        have hi : i ≤ n+k := by dsimp [k]; omega
        apply no_divisor_pair hk half hi gap
        · by_cases one : n-i=1
          · exact Or.inr (by change n-i ∣ p-1; rw [one]; exact one_dvd _)
          by_cases zero : n-i=0
          · exact Or.inl zero
          exact Or.inr (faces _ (by omega) (by omega) (Or.inl (by omega)))
        · by_cases one : i-k=1
          · exact Or.inr (by change i-k ∣ p-1; rw [one]; exact one_dvd _)
          by_cases zero : i-k=0
          · exact Or.inl zero
          exact Or.inr (faces _ (by omega) (by omega) (Or.inr (by omega)))
      · exact clear (test i loIndex)
    · let _ : Fact p.Prime := ⟨hp⟩
      obtain ⟨A,B,R,c,hc,ha,deg,small,dbound,ode,rn,ra,rb⟩ :=
        construct m p large hp hp3 hk wide i (by omega) hip
      change (f i).natDegree=n at deg
      change A.natDegree+B.natDegree < n at small
      have p6 : ¬ p ∣ 6 := by
        intro h
        rcases hp.dvd_mul.mp (show p ∣ 2*3 from h) with d | d
        · have := Nat.le_of_dvd (by decide : 0 < 2) d; omega
        · have := Nat.le_of_dvd (by decide : 0 < 3) d; omega
      have six : (6 : ZMod p) ≠ 0 := (CharP.cast_eq_zero_iff (ZMod p) p 6).not.mpr p6
      have obs := divisor_pole_obstruction A B R (f i) (derivative (f i)) c hc six rn ra rb ode
      have fn : f i ≠ 0 := by intro z; simp [z] at deg; omega
      exact frobenius_no_split (f i) A B c fn hc ha (by omega) (by omega) dbound ode obs split
  · rcases direct i hip with ns | bj
    · exact ns split
    · exact clear bj

end OMA.R_arxiv_2504_17184_R1

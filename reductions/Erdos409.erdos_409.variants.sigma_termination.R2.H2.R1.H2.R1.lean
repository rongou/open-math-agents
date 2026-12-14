import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R1.H2.R1 of step Erdos409.erdos_409.variants.sigma_termination.R2.H2.R1.H2
-- Credit: @SeokhunEom

/-!
Positive excess over a moving prime threshold.

H1 is independent of iteration. It asks about arbitrary nonnegative
integer labels on a finite set of primes. It is motivated by the weighted
distribution of (7/2) log p modulo one. H2 concerns only the dynamics.
The strict inequality on a leaves room to increase it slightly when
transferring a bound to shorter prefixes.

For clarity, throughout the proof v t p counts visits up to time t,
K t Y retains the primes up to t other than those congruent to 7 modulo
12 with seventh power above Y, and T t S is the visit mass on S with
weights 1/(p-1). W S i is its contribution from a single row i.

The key point is why a coefficient strictly less than 1/8 in H1 is
enough. A marked prime p congruent to 7 modulo 12 occurs at least to
the fourth power. At a visit close to the height p^7 it forces a
different prime in the same row or a factor 3 in the next row. First
this bounds the total discarded cost by 85. In a family of disjoint
bands (x_t/L,x_t] for p^7, the same mechanism charges late visits to
old primes. A single old visit is used at most twice across all bands.

The cubic lower bound and H1 force near-cubic growth and a small late
cost on a suitable range. For L=B^k and B^(k+1) bands, one can shrink
one cutoff by L at cost at most 86. This saves (log L)/8. For large
fixed k it contradicts the hypothesized upper bound on the excess.
See packed, choose_time, limit_on_mesh and forbidden.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H2_R1

open Finset Real Filter
open scoped ArithmeticFunction.sigma
open ArithmeticFunction hiding log
open OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1 (normal_form prime_residue no_three)

/-- A finite inequality on arbitrary integer labels of primes. No orbit enters here.
The seventh-power cutoff changes the coefficient of the logarithm of Y. -/
def H1 : Prop :=
  ∀ b a : ℝ, -3/8 ≤ b → b < 5/8 → 0 ≤ a → a < (5/8-b)^2/2 →
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1/8 ∧ ∀ᶠ t : ℕ in atTop, ∀ Y : ℕ, t ≤ Y →
      ∀ v : ℕ → ℕ, let S := (Nat.primesLE t).filter (fun p => p%12≠7 ∨ p^7≤Y)
      (∑ p∈S, max 0 ((v p:ℝ) - 7/2*log p - b) * ((p:ℝ)-1)⁻¹) ≤ a*log (log t) →
      (∑ p∈S, (v p:ℝ)*((p:ℝ)-1)⁻¹) ≤ 21/8*log t + 1/8*log Y + δ*log (log t)

/-- A visit-frequency question for odd nonsquares. Only some d, b and some
arbitrarily long prefixes are needed. The inequality concerns visits in
excess of the threshold, with weight 1/(p-1). -/
def H2 : Prop :=
  ∀ x : ℕ → ℕ, (∀ i, 1<x i) → (∀ i, Odd (x i)) → (∀ i, ¬IsSquare (x i)) →
    (∀ i, x (i+1)+1 = σ 1 (x i)) →
    (∀ i A B : ℕ, x i = A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ)) →
    ∃ d : ℕ, 0<d ∧ ∃ b a : ℝ, -3/8 ≤ b ∧ b < 5/8 ∧ 0 ≤ a ∧ a < (5/8-b)^2/2 ∧
      ∃ᶠ N : ℕ in atTop,
        let S := (Nat.primesLE N).filter (fun p => p%12≠7 ∨ p^7≤x N)
        let v := fun p : ℕ => ((range N).filter fun i => p∣x i ∧ p^(3*d) ≤ (x i)^(d+1)).card
        (∑ p∈S, max 0 ((v p:ℝ) - 7/2*log p - b) * ((p:ℝ)-1)⁻¹) ≤ a*log (log N)

/- A log budget in terms of visits to small prime divisors. -/

-- Some elementary divisor and logarithmic inequalities below also occur in
-- my visit-count reduction for the complementary residue case.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/267677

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

/- Cubic-root growth from a small nontrivial divisor. -/

lemma zcube (n : ℕ) : ((n:ℝ)^((1:ℝ)/3)) ^ 3 = n := by
  rw [←Real.rpow_mul_natCast (by positivity),show (1:ℝ)/3*↑(3:ℕ)=1 by norm_num,Real.rpow_one]

lemma zpos {n : ℕ} (hn : 0<n) : 0 < ((n:ℝ)^((1:ℝ)/3)) := by positivity
lemma zmono : Monotone (fun n : ℕ => (n:ℝ)^((1:ℝ)/3)) := fun i j le => by
  apply le_of_pow_le_pow_left₀ (by decide : 3≠0) (show 0≤((j:ℝ)^((1:ℝ)/3)) by positivity)
  rw [zcube,zcube]
  exact_mod_cast le

lemma zratio {x y q p : ℕ} (h : q^3*y ≤ p^3*x) : (q:ℝ)*((y:ℝ)^((1:ℝ)/3)) ≤ p*((x:ℝ)^((1:ℝ)/3)) := by
  apply le_of_pow_le_pow_left₀ (by decide : 3≠0) (show 0≤(p:ℝ)*((x:ℝ)^((1:ℝ)/3)) by positivity)
  rw [mul_pow,mul_pow,zcube,zcube]
  exact_mod_cast h

lemma z_gain {x y q : ℕ} (gt : 1<x) (xy : x<y) (st : y+1=σ 1 x)
    (qg : 1<q) (dvd : q∣x) :
    ((x:ℝ)^((1:ℝ)/3)) ≤ 7*q*(((y:ℝ)^((1:ℝ)/3))-((x:ℝ)^((1:ℝ)/3))) := by
  have jump : x≤q*(y-x) := gain_of_dvd gt xy st qg dvd
  have h : (7*q+1)^3 ≤ (7*q)^3 + 343*q^2 := by
    nlinarith [show 1≤q by omega]
  have v : (7*q+1)^3*x ≤ (7*q)^3*y := by
    apply (Nat.mul_le_mul_right x h).trans
    rw [add_mul]
    rw [Nat.mul_sub_left_distrib] at jump
    have j : x+q*x≤q*y := by omega
    nlinarith only [Nat.mul_le_mul_left (343*q^2) j]
  have l := zratio v
  push_cast at l
  linarith

lemma weighted_z {p N n m : ℕ} (pr : p.Prime)
    (h : ((N:ℝ)^((1:ℝ)/3)) ≤ 21*p*(((m:ℝ)^((1:ℝ)/3))-((n:ℝ)^((1:ℝ)/3)))) : ((p:ℝ)-1)⁻¹*((N:ℝ)^((1:ℝ)/3)) ≤ 42*(((m:ℝ)^((1:ℝ)/3))-((n:ℝ)^((1:ℝ)/3))) := by
  have pp : 0<(p:ℝ) := by exact_mod_cast pr.pos
  have b := mul_le_mul (charges pr).2 h (show 0≤((N:ℝ)^((1:ℝ)/3)) by positivity) (by positivity)
  apply b.trans
  exact le_of_eq (by field_simp; ring)

/- Two alternatives at a prime congruent to seven modulo twelve. -/

lemma fourth {n p : ℕ} (nz : n ≠ 0) (a : ∀ A B : ℕ, n=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ)) (b : ∀ A B : ℕ, (σ 1 n-1)=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ))
    (pr : p.Prime) (r : p%12=7) (d : p∣n) : p^4∣n := by
  have even : Even (n.factorization p) :=
    Nat.not_odd_iff_even.mp fun o => by have := prime_residue nz a pr o; omega
  have lo := (pr.dvd_iff_one_le_factorization nz).mp d
  apply (pr.pow_dvd_iff_le_factorization nz).mpr
  by_contra! lt
  have e : n.factorization p=2 := by obtain ⟨k,hk⟩ := even; omega
  have v : 3∣σ 1 (p^2) := by
    rw [sigma_one_apply_prime_pow pr,← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
    have h : (p:ZMod 3)=1 := by rw [←ZMod.natCast_mod p 3,show p%3=1 by omega]; rfl
    simp [h]
    decide
  have s := Nat.ordProj_mul_ordCompl_eq_self n p
  have c := (Nat.coprime_ordCompl pr nz).pow_left (n.factorization p)
  apply no_three nz b
  conv_rhs => rw [←s,isMultiplicative_sigma.map_mul_of_coprime c,e]
  exact dvd_mul_of_dvd_left v _

lemma forces_three {a p : ℕ} (pa : a.Prime) (pp : p.Prime)
    (ar : a%12=1) (pr : p%12=7) : 3 ∣ σ 1 (a * (p^2)^2) - 1 := by
  have cp := (Nat.coprime_primes pa pp).mpr (by omega)
  have m : σ 1 (a*(p^2)^2) % 3 = 1 := by
    rw [isMultiplicative_sigma.map_mul_of_coprime ((cp.pow_right 2).pow_right 2),
      prime_sigma pa, ←pow_mul, sigma_one_apply_prime_pow pp]
    apply (ZMod.natCast_eq_natCast_iff _ 1 3).mp
    have x : (p:ZMod 3)=1 := by rw [←ZMod.natCast_mod p 3,show p%3=1 by omega]; rfl
    have y : (a:ZMod 3)=1 := by rw [←ZMod.natCast_mod a 3,show a%3=1 by omega]; rfl
    simp [sum_range_succ,x,y]
    decide
  omega

lemma partner_size {a e v p : ℕ} (ag : 1<a) (ep : 0<e) (vp : 0<v)
    (nonsimple : e≥3 ∨ v>1) :
    ∃ q : ℕ, 1<q ∧ q∣a^e*(p^2*v)^2 ∧ q^3*p^4 ≤ a^e*(p^2*v)^2 := by
  have ad : a ∣ a^e*(p^2*v)^2 := dvd_mul_of_dvd_left (dvd_pow_self a ep.ne') _
  have eq : a^e*(p^2*v)^2 = (a^e*v^2)*p^4 := by ring
  rcases nonsimple with h|h
  · refine ⟨a,ag,ad,?_⟩
    rw [eq]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by omega) h).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))
  rcases le_total a v with l|l
  · refine ⟨a,ag,ad,?_⟩
    rw [eq,show a^3=a*a^2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_self_pow ep.ne' _) (Nat.pow_le_pow_left l _))
  have vv : v∣a^e*(p^2*v)^2 := dvd_mul_of_dvd_right
    ((dvd_mul_left v (p^2)).trans (dvd_pow_self _ (by decide))) _
  refine ⟨v,h,vv,?_⟩
  rw [eq,show v^3=v*v^2 by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (l.trans (Nat.le_self_pow ep.ne' _)))

theorem seventh_partner {n p : ℕ} (nz : n≠0) (ns : ¬IsSquare n)
    (a : ∀ A B : ℕ, n=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ)) (b : ∀ A B : ℕ, (σ 1 n-1)=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ))
    (pr : p.Prime) (r : p%12=7) (dv : p∣n) :
    (∃ q : ℕ, 1<q ∧ q∣n ∧ q^3*p^4≤n) ∨ 3∣σ 1 n-1 := by
  obtain ⟨s,e,u,ps,sr,er,_,eq,_,oe⟩ := normal_form nz a b ns
  have cp := (Nat.coprime_primes pr ps).mpr (by omega)
  have f := fourth nz a b pr r dv
  rw [eq] at f
  have h : p^4∣u^2 := ((cp.pow_right e).pow_left 4).dvd_of_dvd_mul_left f
  have up : 0<u := Nat.pos_of_ne_zero (by intro o; simp [o] at eq; omega)
  have v : p^2∣u := by
    have l := (pr.pow_dvd_iff_le_factorization (by positivity : u^2≠0)).mp h
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at l
    exact (pr.pow_dvd_iff_le_factorization up.ne').mpr (by omega)
  obtain ⟨v,hv⟩ := v
  rw [hv] at eq
  have vp : 0<v := Nat.pos_of_ne_zero (by intro o; simp [o] at hv; omega)
  by_cases simple : e=1 ∧ v=1
  · rw [simple.1,simple.2,pow_one,mul_one] at eq
    exact Or.inr (by rw [eq]; exact forces_three ps pr sr r)
  left
  rw [eq]
  exact partner_size ps.one_lt oe.pos vp (by omega)

lemma unbalanced {s e v p L : ℕ} (sp : 1 < s) (vp : 0<v) (ep : Odd e)
    (pp : 0 < p) (big : p*L < s) (small : s^e*(p^2*v)^2 < p^7*L) :
    e=1 ∧ v < p := by
  have b : s^e*v^2 < p^3*L := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (p^4))
    calc
      _ = s^e*(p^2*v)^2 := by ring
      _ < p^7*L := small
      _ = _ := by ring
  have t : p^3*L < s*p^2 := calc
    _ = p*L*p^2 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right big (by positivity)
  have base : s ≤ s^e := Nat.le_self_pow ep.pos.ne' _
  have vlt : v < p := by
    by_contra! lo
    exact (b.trans t).not_ge (Nat.mul_le_mul base (Nat.pow_le_pow_left lo _))
  by_cases ee : 3≤e
  · have pL : 1≤L := by by_contra! h; simp [Nat.lt_one_iff.mp h] at small
    have ps : p < s := (Nat.le_mul_of_pos_right _ pL).trans_lt big
    have lo : s*p^2 ≤ s^e*v^2 := calc
      _ ≤ s*s^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ps.le _)
      _ = s^3 := by ring
      _ ≤ s^e := Nat.pow_le_pow_right (by omega) ee
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
    exact ((b.trans t).not_ge lo).elim
  obtain ⟨k,hk⟩ := ep
  exact ⟨by omega,vlt⟩

theorem companion {n p L : ℕ} (nz : n≠0) (ns : ¬IsSquare n)
    (a : ∀ A B : ℕ, n=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ)) (b : ∀ A B : ℕ, (σ 1 n-1)=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ))
    (pr : p.Prime) (r : p%12=7) (dv : p∣n) (lp : 0<L) (size : n < p^7*L) :
    (∃ q : ℕ, q.Prime ∧ q≠p ∧ q∣n ∧ q ≤ p*L) ∨ 3∣σ 1 n-1 := by
  obtain ⟨s,e,u,ps,sr,er,_,eq,_,oe⟩ := normal_form nz a b ns
  have cp := (Nat.coprime_primes pr ps).mpr (by omega)
  have f := fourth nz a b pr r dv
  rw [eq] at f
  have h : p^4∣u^2 := ((cp.pow_right e).pow_left 4).dvd_of_dvd_mul_left f
  have up : 0<u := Nat.pos_of_ne_zero (by intro o; simp [o] at eq; omega)
  have v : p^2∣u := by
    have l := (pr.pow_dvd_iff_le_factorization (by positivity : u^2≠0)).mp h
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at l
    exact (pr.pow_dvd_iff_le_factorization up.ne').mpr (by omega)
  obtain ⟨v,hv⟩ := v
  rw [hv] at eq
  have vp : 0<v := Nat.pos_of_ne_zero (by intro o; simp [o] at hv; omega)
  by_cases big : s ≤ p*L
  · left
    refine ⟨s,ps,by omega,?_,big⟩
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_pow_self s oe.pos.ne') _
  rw [eq] at size
  obtain ⟨ex,vl⟩ := unbalanced ps.one_lt vp oe pr.pos (lt_of_not_ge big) size
  by_cases van : v=1
  · rw [ex,van,pow_one,mul_one] at eq
    exact Or.inr (by rw [eq]; exact forces_three ps pr sr r)
  have qlt := (Nat.minFac_le vp).trans_lt vl
  left
  refine ⟨v.minFac,Nat.minFac_prime van,qlt.ne,?_,qlt.le.trans (Nat.le_mul_of_pos_right _ lp)⟩
  rw [eq]
  exact dvd_mul_of_dvd_right (((Nat.minFac_dvd v).trans (dvd_mul_left v (p^2))).trans
    (dvd_pow_self _ (by decide))) _

/- An odd chain gains at least a seventh in cube root at every step. -/

lemma next_ok {x : ℕ → ℕ}
    (h : StrictMono x ∧ (∀ i, 1<x i) ∧ (∀ i, x (i+1)+1=σ 1 (x i)) ∧
      (∀ i, ¬IsSquare (x i)) ∧ (∀ i, ∀ A B : ℕ, x i=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ))) (i : ℕ) :
    ∀ A B : ℕ, σ 1 (x i)-1=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ) := by
  rw [←h.2.2.1,Nat.add_sub_cancel]
  exact h.2.2.2.2 _

lemma not_prime {x : ℕ → ℕ}
    (h : StrictMono x ∧ (∀ i, 1<x i) ∧ (∀ i, x (i+1)+1=σ 1 (x i)) ∧
      (∀ i, ¬IsSquare (x i)) ∧ (∀ i, ∀ A B : ℕ, x i=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ))) (i : ℕ) : ¬(x i).Prime := by
  intro pr
  exact (h.1 (Nat.lt_succ_self i)).ne
    (Nat.add_right_cancel ((h.2.2.1 i).trans (prime_sigma pr))).symm

lemma small_factor {x : ℕ → ℕ}
    (h : StrictMono x ∧ (∀ i, 1<x i) ∧ (∀ i, x (i+1)+1=σ 1 (x i)) ∧
      (∀ i, ¬IsSquare (x i)) ∧ (∀ i, ∀ A B : ℕ, x i=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ))) (i : ℕ) :
    ∃ q : ℕ, 1<q ∧ q∣x i ∧ q^3≤x i := by
  have nz := (Nat.zero_lt_of_lt (h.2.1 i)).ne'
  obtain ⟨p,e,u,pr,_,_,_,eq,_,odd⟩ :=
    normal_form nz (h.2.2.2.2 i) (next_ok h i) (h.2.2.2.1 i)
  have v : 0<u := Nat.pos_of_ne_zero (by intro o; simp [o] at eq; omega)
  have a : e≥3 ∨ u>1 := by
    have n := not_prime h i
    by_contra! bad
    obtain ⟨k,hk⟩ := odd
    rw [show e=1 by omega,show u=1 by omega,pow_one,one_pow,mul_one] at eq
    exact n (eq.symm ▸ pr)
  have f := partner_size (p:=1) pr.one_lt odd.pos v a
  rw [eq]
  simpa only [one_pow,one_mul,mul_one] using f

theorem cubic {x : ℕ → ℕ}
    (h : StrictMono x ∧ (∀ i, 1<x i) ∧ (∀ i, x (i+1)+1=σ 1 (x i)) ∧
      (∀ i, ¬IsSquare (x i)) ∧ (∀ i, ∀ A B : ℕ, x i=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ))) (i : ℕ) : i^3 ≤ 343*x i := by
  let z (n : ℕ) := (n:ℝ)^((1:ℝ)/3)
  have b (j : ℕ) : (j:ℝ) ≤ 7*z (x j) := by
    induction j with
    | zero =>
      have l : 0<z (x 0) := zpos (Nat.zero_lt_of_lt (h.2.1 _))
      simp only [Nat.cast_zero]
      positivity
    | succ j ih =>
      obtain ⟨q,qg,d,u⟩ := small_factor h j
      have a : (q:ℝ) ≤ z (x j) := by
        apply le_of_pow_le_pow_left₀ (by decide : 3≠0) (zpos (Nat.zero_lt_of_lt (h.2.1 j))).le
        rw [zcube]
        exact_mod_cast u
      have g : z (x j) ≤ 7*q*(z (x (j+1))-z (x j)) :=
        z_gain (h.2.1 j) (h.1 (Nat.lt_succ_self _)) (h.2.2.1 j) qg d
      have r : 1 ≤ 7*(z (x (j+1))-z (x j)) := by
        apply le_of_mul_le_mul_left _ (show (0:ℝ)<q by positivity)
        rw [mul_one]
        exact (a.trans g).trans_eq (by ring)
      push_cast
      linarith
  have r := pow_le_pow_left₀ (Nat.cast_nonneg i) (b i) 3
  rw [mul_pow,zcube] at r
  norm_num at r
  exact_mod_cast r

lemma below_power {x : ℕ → ℕ}
    (h : StrictMono x ∧ (∀ i, 1<x i) ∧ (∀ i, x (i+1)+1=σ 1 (x i)) ∧
      (∀ i, ¬IsSquare (x i)) ∧ (∀ i, ∀ A B : ℕ, x i=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ))) {d : ℕ} (dp : 0<d) :
    ∃ I : ℕ, ∀ i ≥ I, i^(3*d-1) ≤ (x i)^d := by
  refine ⟨343^d,?_⟩
  intro i e
  apply le_of_mul_le_mul_right _ ((pow_pos (by decide : 0<343) d).trans_le e)
  rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤3*d),pow_mul]
  apply (Nat.pow_le_pow_left (cubic h i) d).trans
  rw [mul_pow,mul_comm]
  exact Nat.mul_le_mul_left _ e

/- Lost primes beyond the seventh root of the endpoint cost at most 85 in total. -/

lemma mem_lost {x X p : ℕ} (h : p∈(x.primeFactors.filter fun p => p%12=7 ∧ X < p^7)) :
    p.Prime ∧ p∣x ∧ x≠0 ∧ p%12=7 ∧ X < p^7 := by
  obtain ⟨u,v⟩ := mem_filter.mp h
  obtain ⟨pr,d,nz⟩ := Nat.mem_primeFactors.mp u
  exact ⟨pr,d,nz,v⟩

lemma lost_one {x X : ℕ} (small : x≤X) (a : ∀ A B : ℕ, x=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ)) (b : ∀ A B : ℕ, (σ 1 x-1)=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    ((x.primeFactors.filter fun p => p%12=7 ∧ X < p^7)).card ≤ 1 := by
  rw [card_le_one]
  intro p hp q hq
  obtain ⟨pp,pd,nz,pr,px⟩ := mem_lost hp
  obtain ⟨pq,qd,_,qr,qx⟩ := mem_lost hq
  by_contra ne
  have cp := ((Nat.coprime_primes pp pq).mpr ne).pow 4 4
  have le := Nat.le_of_dvd (Nat.pos_of_ne_zero nz)
    (cp.mul_dvd_of_dvd_of_dvd (fourth nz a b pp pr pd) (fourth nz a b pq qr qd))
  have g : (min p q)^7≤x := by
    apply le_trans _ le
    apply (Nat.pow_le_pow_right (show 0 < min p q from lt_min pp.pos pq.pos)
      (by decide : 7 ≤ 4+4)).trans
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (min_le_left ..) _) (Nat.pow_le_pow_left (min_le_right ..) _)
  rcases le_total p q with h|h
  · rw [min_eq_left h] at g; omega
  rw [min_eq_right h] at g; omega

lemma charge_lost {x y w X p : ℕ} (gt : 1<x) (xy : x<y) (yw : y<w)
    (st : y+1=σ 1 x) (st' : w+1=σ 1 y)
    (ns : ¬IsSquare x)
    (a : ∀ A B : ℕ, x=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ)) (b : ∀ A B : ℕ, y=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ)) (hp : p∈(x.primeFactors.filter fun p => p%12=7 ∧ X < p^7)) :
    ((p:ℝ)-1)⁻¹*((X:ℝ)^((1:ℝ)/3)) ≤ 42*(((w:ℝ)^((1:ℝ)/3))-((x:ℝ)^((1:ℝ)/3))) := by
  obtain ⟨pp,pd,nz,pr,px⟩ := mem_lost hp
  have bn : ∀ A B : ℕ, (σ 1 x-1)=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ) := by rw [←st,Nat.add_sub_cancel]; exact b
  have xm := zmono xy.le
  have ym := zmono yw.le
  apply weighted_z pp
  rcases seventh_partner nz ns a bn pp pr pd with ⟨q,qg,dq,u⟩|small
  · have l : q^3*X ≤ p^3*x := by
      apply (Nat.mul_le_mul_left _ px.le).trans
      rw [show q^3*p^7 = p^3*(q^3*p^4) by ring]
      exact Nat.mul_le_mul_left _ u
    have r := zratio l
    have g := z_gain gt xy st qg dq
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<q by positivity)
    apply r.trans
    apply (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg p)).trans
    have c : 7*(((y:ℝ)^((1:ℝ)/3))-((x:ℝ)^((1:ℝ)/3))) ≤ 21*(((w:ℝ)^((1:ℝ)/3))-((x:ℝ)^((1:ℝ)/3))) := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left c (show 0≤(p:ℝ)*q by positivity)]
  rw [←st,Nat.add_sub_cancel] at small
  have d : p^4 ≤ x := Nat.le_of_dvd (by omega) (fourth nz a bn pp pr pd)
  have l := zratio (q:=1) (x:=x) (p:=p) (y:=X) (by
    rw [one_pow,one_mul]
    apply px.le.trans
    rw [show p^7=p^3*p^4 by ring]
    exact Nat.mul_le_mul_left _ d)
  norm_num at l
  have v : ((x:ℝ)^((1:ℝ)/3)) ≤ 21*(((w:ℝ)^((1:ℝ)/3))-((x:ℝ)^((1:ℝ)/3))) := by
    have u := z_gain (gt.trans xy) yw st' (by decide : 1<3) small
    push_cast at u
    linarith
  apply l.trans
  nlinarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) p)]

lemma single {x : ℕ → ℕ}
    (h : StrictMono x ∧ (∀ i, 1<x i) ∧ (∀ i, x (i+1)+1=σ 1 (x i)) ∧
      (∀ i, ¬IsSquare (x i)) ∧ (∀ i, ∀ A B : ℕ, x i=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ))) {i N : ℕ} (hi : i≤N) {b : ℝ} (bn : 0≤b)
    (f : ∀ p ∈ ((x i).primeFactors.filter fun p => p%12=7 ∧ (x N) < p^7), ((p:ℝ)-1)⁻¹≤b) :
    (∑ p∈(x i).primeFactors with p%12=7 ∧ (x N) < p^7, ((p:ℝ)-1)⁻¹) ≤ b := by
  apply (sum_le_sum f).trans
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_of_le_one_left bn
  exact_mod_cast lost_one (h.1.monotone hi) (h.2.2.2.2 i) (next_ok h i)

lemma two {x : ℕ → ℕ}
    (h : StrictMono x ∧ (∀ i, 1<x i) ∧ (∀ i, x (i+1)+1=σ 1 (x i)) ∧
      (∀ i, ¬IsSquare (x i)) ∧ (∀ i, ∀ A B : ℕ, x i=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ))) {i N : ℕ} (hi : i≤N) :
    (∑ p∈(x i).primeFactors with p%12=7 ∧ (x N) < p^7, ((p:ℝ)-1)⁻¹) * (((x N):ℝ)^((1:ℝ)/3)) ≤ 42*((((x (i+2)):ℝ)^((1:ℝ)/3))-(((x i):ℝ)^((1:ℝ)/3))) := by
  have zp := zpos (Nat.zero_lt_of_lt (h.2.1 N))
  rw [←le_div_iff₀ zp]
  have lo := zmono (h.1.monotone (show i ≤ i+2 by omega))
  apply single h hi (by positivity [sub_nonneg.mpr lo])
  intro p hp
  rw [le_div_iff₀ zp]
  exact charge_lost (h.2.1 i) (h.1 (Nat.lt_succ_self _)) (h.1 (Nat.lt_succ_self _))
    (h.2.2.1 i) (h.2.2.1 (i+1)) (h.2.2.2.1 i) (h.2.2.2.2 i) (h.2.2.2.2 (i+1)) hp

theorem loss_sum {x : ℕ → ℕ}
    (h : StrictMono x ∧ (∀ i, 1<x i) ∧ (∀ i, x (i+1)+1=σ 1 (x i)) ∧
      (∀ i, ¬IsSquare (x i)) ∧ (∀ i, ∀ A B : ℕ, x i=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ))) (N : ℕ) : ∑ i ∈ range N, (∑ p∈(x i).primeFactors with p%12=7 ∧ (x N) < p^7, ((p:ℝ)-1)⁻¹) ≤ 85 := by
  cases N with
  | zero => simp
  | succ N =>
    have last : (∑ p∈(x N).primeFactors with p%12=7 ∧ (x (N+1)) < p^7, ((p:ℝ)-1)⁻¹) ≤ 1 := by
      apply single h (Nat.le_succ _) (by norm_num)
      intro p hp
      have pr := (mem_lost hp).1
      have l : (2:ℝ) ≤ p := by exact_mod_cast pr.two_le
      exact (inv_le_one₀ (by linarith)).mpr (by linarith)
    rw [sum_range_succ]
    suffices b : ∑ i ∈ range N, (∑ p∈(x i).primeFactors with p%12=7 ∧ (x (N+1)) < p^7, ((p:ℝ)-1)⁻¹) ≤ 84 by linarith
    let F (i : ℕ) := (((x (i+1)):ℝ)^((1:ℝ)/3))+(((x i):ℝ)^((1:ℝ)/3))
    have u : ∀ i∈range N, (∑ p∈(x i).primeFactors with p%12=7 ∧ (x (N+1)) < p^7, ((p:ℝ)-1)⁻¹)*(((x (N+1)):ℝ)^((1:ℝ)/3)) ≤ 42*(F (i+1)-F i) := by
      intro i hi
      have e : F (i+1)-F i = (((x (i+2)):ℝ)^((1:ℝ)/3))-(((x i):ℝ)^((1:ℝ)/3)) := by unfold F; ring
      rw [e]
      exact two h ((mem_range.mp hi).le.trans (Nat.le_succ N))
    have r := sum_le_sum u
    rw [←sum_mul,←mul_sum,sum_range_sub] at r
    apply le_of_mul_le_mul_right _ (zpos (Nat.zero_lt_of_lt (h.2.1 (N+1))))
    apply r.trans
    have a := zpos (Nat.zero_lt_of_lt (h.2.1 0))
    have b := zpos (Nat.zero_lt_of_lt (h.2.1 1))
    have c := zmono (h.1.monotone (Nat.le_succ N))
    dsimp only [F]
    linarith

/- Swap the two orders of summation and bound discarded visits by their unrestricted cost. -/

lemma kp {K : ℕ → ℕ → Finset ℕ} (hk : ∀ t Y, K t Y =
      (Nat.primesLE t).filter (fun p => p%12≠7 ∨ p^7≤Y)) {t Y p : ℕ} (e : p∈K t Y) : p.Prime := by
  rw [hk] at e
  exact (Nat.mem_primesLE.mp (mem_filter.mp e).1).2

lemma nest {K : ℕ → ℕ → Finset ℕ} (hk : ∀ t Y, K t Y =
      (Nat.primesLE t).filter (fun p => p%12≠7 ∨ p^7≤Y)) {t N Y X : ℕ} (a : t≤N) (b : Y≤X) : K t Y ⊆ K N X := by
  rw [hk,hk]
  intro p hp
  obtain ⟨m,u⟩ := mem_filter.mp hp
  obtain ⟨d,e⟩ := Nat.mem_primesLE.mp m
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨d.trans a,e⟩,u.imp_right (fun f => f.trans b)⟩

lemma visits_rows {x : ℕ → ℕ} {d : ℕ} {v : ℕ → ℕ → ℕ} (hv : ∀ t p, v t p =
      ((range t).filter fun i => p∣x i ∧ p^(3*d) ≤ (x i)^(d+1)).card)
    {T : ℕ → Finset ℕ → ℝ} (ht : ∀ t S, T t S =
      ∑ p∈S, (v t p:ℝ)*((p:ℝ)-1)⁻¹)
    {W : Finset ℕ → ℕ → ℝ} (hw : ∀ S i, W S i =
      ∑ p∈S with p∣x i ∧ p^(3*d) ≤ (x i)^(d+1), ((p:ℝ)-1)⁻¹) (N : ℕ) (S : Finset ℕ) :
    T N S = ∑ i ∈ range N, W S i := by
  simp only [ht,hw,sum_filter]
  rw [sum_comm (s:=range N)]
  apply sum_congr rfl
  intro p _
  simp only [←sum_filter,hv,sum_const,nsmul_eq_mul]

lemma early {x : ℕ → ℕ}
    (h : StrictMono x ∧ (∀ i, 1<x i) ∧ (∀ i, x (i+1)+1=σ 1 (x i)) ∧
      (∀ i, ¬IsSquare (x i)) ∧ (∀ i, ∀ A B : ℕ, x i=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ)))
    {d : ℕ} {v : ℕ → ℕ → ℕ} (hv : ∀ t p, v t p =
      ((range t).filter fun i => p∣x i ∧ p^(3*d) ≤ (x i)^(d+1)).card)
    {T : ℕ → Finset ℕ → ℝ} (ht : ∀ t S, T t S =
      ∑ p∈S, (v t p:ℝ)*((p:ℝ)-1)⁻¹) (N : ℕ) (S : Finset ℕ)
    (f : ∀ p∈S, p.Prime ∧ p%12=7 ∧ x N < p^7) : T N S ≤ 85 := by
  rw [visits_rows hv ht (x:=x) (d:=d) (W:=fun S i =>
    ∑ p∈S with p∣x i ∧ p^(3*d) ≤ (x i)^(d+1), ((p:ℝ)-1)⁻¹) (fun _ _ => rfl)]
  apply le_trans _ (loss_sum h N)
  apply sum_le_sum
  intro i _
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨e,dv,_⟩ := mem_filter.mp hp
    obtain ⟨a,b,g⟩ := f p e
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨a,dv,(Nat.zero_lt_of_lt (h.2.1 i)).ne'⟩,b,g⟩
  · intro p hp _
    exact (charges (mem_lost hp).1).1.le

theorem budget {x : ℕ → ℕ}
    (h : StrictMono x ∧ (∀ i, 1<x i) ∧ (∀ i, x (i+1)+1=σ 1 (x i)) ∧
      (∀ i, ¬IsSquare (x i)) ∧ (∀ i, ∀ A B : ℕ, x i=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ)))
    {d : ℕ} (dp : 0<d) {v : ℕ → ℕ → ℕ} (hv : ∀ t p, v t p =
      ((range t).filter fun i => p∣x i ∧ p^(3*d) ≤ (x i)^(d+1)).card)
    {K : ℕ → ℕ → Finset ℕ} (hk : ∀ t Y, K t Y =
      (Nat.primesLE t).filter (fun p => p%12≠7 ∨ p^7≤Y))
    {T : ℕ → Finset ℕ → ℝ} (ht : ∀ t S, T t S =
      ∑ p∈S, (v t p:ℝ)*((p:ℝ)-1)⁻¹) :
    ∃ C : ℝ, ∀ N : ℕ, 1<N → log (x N) ≤ C + T N (K N (x N)) + log (x N)/log N := by
  obtain ⟨C,f⟩ := total_price dp h.1 h.2.1 h.2.2.1 (not_prime h) (below_power h dp)
  refine ⟨C+85,?_⟩
  intro N ng
  have u : K N (x N) ⊆ Nat.primesLE N := by rw [hk]; exact filter_subset _ _
  have e : T N (Nat.primesLE N \ K N (x N)) + T N (K N (x N)) = T N (Nat.primesLE N) := by
    simp only [ht]
    exact sum_sdiff u
  have m : T N (Nat.primesLE N \ K N (x N)) ≤ 85 := by
    apply early h hv ht
    intro p hp
    obtain ⟨a,b⟩ := mem_sdiff.mp hp
    rw [hk] at b
    have no : ¬(p%12≠7 ∨ p^7≤x N) := fun q => b (mem_filter.mpr ⟨a,q⟩)
    push Not at no
    exact ⟨(Nat.mem_primesLE.mp a).2,no⟩
  have g : log (x N) ≤ C + T N (Nat.primesLE N) + log (x N)/log N := by
    simp only [ht,hv]
    exact f N ng
  linarith only [e,m,g]

/- Only one large marked divisor can contribute in any given row. -/

lemma room {H X Y L n p : ℕ} (a : 27≤X ∧ 3≤H ∧ 0<L ∧ L^21≤X ∧
      Y*L^7≤H^7 ∧ Y^7≤X^8 ∧ Y^3*L^7≤X^4)
    (m : p.Prime ∧ p%12=7 ∧ p∣n ∧
      X < p^7 ∧ p^7≤Y ∧ n < p^7*L) : L^3 ≤ p ∧ p*L≤H ∧ Y < p^8 := by
  have f := m.2.2.2.1
  constructor
  · apply (Nat.pow_le_pow_iff_left (by decide : 7≠0)).mp
    rw [←pow_mul]
    exact a.2.2.2.1.trans f.le
  constructor
  · apply (Nat.pow_le_pow_iff_left (by decide : 7≠0)).mp
    rw [mul_pow]
    exact (Nat.mul_le_mul_right _ m.2.2.2.2.1).trans a.2.2.2.2.1
  apply (Nat.pow_lt_pow_iff_left (by decide : 7≠0)).mp
  rw [←pow_mul,show 8*7=7*8 by decide,pow_mul]
  exact a.2.2.2.2.2.1.trans_lt ((Nat.pow_lt_pow_iff_left (by decide : 8≠0)).mpr f)

lemma one_mark {H X Y L n p q : ℕ} (a : 27≤X ∧ 3≤H ∧ 0<L ∧ L^21≤X ∧
      Y*L^7≤H^7 ∧ Y^7≤X^8 ∧ Y^3*L^7≤X^4)
    (m : p.Prime ∧ p%12=7 ∧ p∣n ∧
      X < p^7 ∧ p^7≤Y ∧ n < p^7*L) (t : q.Prime ∧ q%12=7 ∧ q∣n ∧
      X < q^7 ∧ q^7≤Y ∧ n < q^7*L)
    (nz : n≠0) (u : n≤Y) (x : ∀ A B : ℕ, n=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ)) (y : ∀ A B : ℕ, (σ 1 n-1)=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ)) : p=q := by
  by_contra ne
  have d := ((Nat.coprime_primes m.1 t.1).mpr ne).pow 4 4
  have r := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) (d.mul_dvd_of_dvd_of_dvd
    (fourth nz x y m.1 m.2.1 m.2.2.1) (fourth nz x y t.1 t.2.1 t.2.2.1))
  have s : (min p q)^8 ≤ Y := by
    rw [show (8:ℕ)=4+4 by decide,pow_add]
    apply le_trans _ (r.trans u)
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (min_le_left ..) _) (Nat.pow_le_pow_left (min_le_right ..) _)
  rcases le_total p q with h|h
  · rw [min_eq_left h] at s
    exact (room a m).2.2.not_ge s
  rw [min_eq_right h] at s
  exact (room a t).2.2.not_ge s

lemma inside {H X Y L n p q : ℕ} {K : ℕ → ℕ → Finset ℕ} (hk : ∀ t Y, K t Y =
      (Nat.primesLE t).filter (fun p => p%12≠7 ∨ p^7≤Y))
    (a : 27≤X ∧ 3≤H ∧ 0<L ∧ L^21≤X ∧
      Y*L^7≤H^7 ∧ Y^7≤X^8 ∧ Y^3*L^7≤X^4)
    (m : p.Prime ∧ p%12=7 ∧ p∣n ∧
      X < p^7 ∧ p^7≤Y ∧ n < p^7*L) (nz : n≠0)
    (x : ∀ A B : ℕ, n=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ)) (y : ∀ A B : ℕ, (σ 1 n-1)=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ)) (pr : q.Prime) (ne : q≠p)
    (d : q∣n) (f : q ≤ p*L) :
    q∈K H X ∧ q^3≤n := by
  obtain ⟨l,t,_⟩ := room a m
  have u := fourth nz x y m.1 m.2.1 m.2.2.1
  have pn := Nat.pos_of_ne_zero nz
  have z := Nat.le_of_dvd pn u
  constructor
  · rw [hk]
    refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨f.trans t,pr⟩,or_iff_not_imp_left.mpr ?_⟩
    intro qr
    have e := ((Nat.coprime_primes m.1 pr).mpr ne.symm).pow 4 4
    have r := Nat.le_of_dvd pn (e.mul_dvd_of_dvd_of_dvd u (fourth nz x y pr (not_not.mp qr) d))
    have g : q^4 ≤ p^3*L := by
      apply le_of_mul_le_mul_left _ (pow_pos m.1.pos 4)
      exact r.trans (m.2.2.2.2.2.le.trans_eq (by ring))
    apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
    rw [←pow_mul,show 7*4=4*7 by decide,pow_mul]
    apply (Nat.pow_le_pow_left g _).trans
    rw [mul_pow,←pow_mul,show 3*7=7*3 by decide,pow_mul]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left m.2.2.2.2.1 3)).trans a.2.2.2.2.2.2
  apply le_trans _ z
  apply (Nat.pow_le_pow_left f 3).trans
  rw [mul_pow,pow_succ p 3]
  exact Nat.mul_le_mul_left _ l

/- Pay for a marked visit from a different prime on one of two consecutive rows. -/

lemma charge {p q L : ℕ} (a : p.Prime) (b : q.Prime) (f : q ≤ p*L) :
    ((p:ℝ)-1)⁻¹ ≤ 2*(L:ℝ)*((q:ℝ)-1)⁻¹ := by
  have e : (q:ℝ) ≤ (p:ℝ)*L := by exact_mod_cast f
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast a.two_le
  have q2 : (2:ℝ) ≤ q := by exact_mod_cast b.two_le
  rw [←div_eq_mul_inv,le_div_iff₀ (by linarith : (0:ℝ)<q-1),inv_mul_eq_div,
    div_le_iff₀ (by linarith : (0:ℝ) < p-1)]
  nlinarith [mul_le_mul_of_nonneg_right p2 (Nat.cast_nonneg L : (0:ℝ)≤L)]


lemma row_nonneg {x : ℕ → ℕ} {d : ℕ} {W : Finset ℕ → ℕ → ℝ} (hw : ∀ S i, W S i =
      ∑ p∈S with p∣x i ∧ p^(3*d) ≤ (x i)^(d+1), ((p:ℝ)-1)⁻¹)
    {S : Finset ℕ} (s : ∀ p∈S, Nat.Prime p) (i : ℕ) : 0 ≤ W S i := by
  rw [hw]
  exact sum_nonneg (fun p hp => (charges (s p (mem_filter.mp hp).1)).1.le)

lemma take_one {x : ℕ → ℕ} {d i p q H X L : ℕ} {K : ℕ → ℕ → Finset ℕ} (hk : ∀ t Y, K t Y =
      (Nat.primesLE t).filter (fun p => p%12≠7 ∨ p^7≤Y))
    {W : Finset ℕ → ℕ → ℝ} (hw : ∀ S i, W S i =
      ∑ p∈S with p∣x i ∧ p^(3*d) ≤ (x i)^(d+1), ((p:ℝ)-1)⁻¹) (a : p.Prime) (f : q ≤ p*L)
    (e : q∈K H X) (dv : q∣x i) (b : q^3≤x i) :
    ((p:ℝ)-1)⁻¹ ≤ 2*(L:ℝ)*W (K H X) i := by
  apply (charge a (kp hk e) f).trans
  rw [hw]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply single_le_sum (f := fun r : ℕ => ((r:ℝ)-1)⁻¹)
    (fun r hr => (charges (kp hk (mem_filter.mp hr).1)).1.le)
  refine mem_filter.mpr ⟨e,dv,?_⟩
  rw [pow_mul]
  have xp := (pow_pos (kp hk e).pos 3).trans_le b
  exact (Nat.pow_le_pow_left b d).trans (Nat.pow_le_pow_right xp (Nat.le_succ _))

lemma payment {x : ℕ → ℕ}
    (h : StrictMono x ∧ (∀ i, 1<x i) ∧ (∀ i, x (i+1)+1=σ 1 (x i)) ∧
      (∀ i, ¬IsSquare (x i)) ∧ (∀ i, ∀ A B : ℕ, x i=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ)))
    {d i p H X Y L : ℕ} {K : ℕ → ℕ → Finset ℕ} (hk : ∀ t Y, K t Y =
      (Nat.primesLE t).filter (fun p => p%12≠7 ∨ p^7≤Y))
    {W : Finset ℕ → ℕ → ℝ} (hw : ∀ S i, W S i =
      ∑ p∈S with p∣x i ∧ p^(3*d) ≤ (x i)^(d+1), ((p:ℝ)-1)⁻¹)
    (z : 27≤X ∧ 3≤H ∧ 0<L ∧ L^21≤X ∧
      Y*L^7≤H^7 ∧ Y^7≤X^8 ∧ Y^3*L^7≤X^4) (a : X≤x i)
    (m : p.Prime ∧ p%12=7 ∧ p∣x i ∧
      X < p^7 ∧ p^7≤Y ∧ x i < p^7*L) :
    ((p:ℝ)-1)⁻¹ ≤ 2*(L:ℝ) * (W (K H X) i + W (K H X) (i+1)) := by
  have nz := (Nat.zero_lt_of_lt (h.2.1 i)).ne'
  have non (j : ℕ) : 0 ≤ 2*(L:ℝ)*W (K H X) j :=
    mul_nonneg (by positivity) (row_nonneg hw (fun _ hp => kp hk hp) _)
  rw [mul_add]
  rcases companion nz (h.2.2.2.1 i) (h.2.2.2.2 i) (next_ok h i) m.1 m.2.1 m.2.2.1 z.2.2.1 m.2.2.2.2.2 with
    ⟨q,pr,ne,dv,le⟩|dv
  · obtain ⟨e,b⟩ := inside hk z m nz (h.2.2.2.2 i) (next_ok h i) pr ne dv le
    exact (take_one hk hw m.1 le e dv b).trans (le_add_of_nonneg_right (non _))
  rw [←h.2.2.1,Nat.add_sub_cancel] at dv
  have u := m.2.1
  have le : 3 ≤ p*L := (show 3 ≤ p by omega).trans (Nat.le_mul_of_pos_right _ z.2.2.1)
  have e : 3 ∈ K H X := by
    rw [hk]
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨z.2.1,Nat.prime_three⟩,Or.inl (by decide)⟩
  have b : 3^3 ≤ x (i+1) := z.1.trans (a.trans (h.1 (Nat.lt_succ_self _)).le)
  exact (take_one hk hw m.1 le e dv b).trans (le_add_of_nonneg_left (non i))

/- Bound a whole row by two old rows, then sum in the time variable. -/

lemma one_row {x : ℕ → ℕ}
    (h : StrictMono x ∧ (∀ i, 1<x i) ∧ (∀ i, x (i+1)+1=σ 1 (x i)) ∧
      (∀ i, ¬IsSquare (x i)) ∧ (∀ i, ∀ A B : ℕ, x i=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ)))
    {d H X Y L i : ℕ} {K : ℕ → ℕ → Finset ℕ} (hk : ∀ t Y, K t Y =
      (Nat.primesLE t).filter (fun p => p%12≠7 ∨ p^7≤Y))
    {W : Finset ℕ → ℕ → ℝ} (hw : ∀ S i, W S i =
      ∑ p∈S with p∣x i ∧ p^(3*d) ≤ (x i)^(d+1), ((p:ℝ)-1)⁻¹)
    (z : 27≤X ∧ 3≤H ∧ 0<L ∧ L^21≤X ∧
      Y*L^7≤H^7 ∧ Y^7≤X^8 ∧ Y^3*L^7≤X^4) (a : X≤x i) (b : x i≤Y) (S : Finset ℕ)
    (f : ∀ p ∈ S, p ∣ x i → p.Prime ∧ p%12=7 ∧ p∣x i ∧
      X < p^7 ∧ p^7≤Y ∧ x i < p^7*L) :
    W S i ≤ 2*(L:ℝ) * (W (K H X) i + W (K H X) (i+1)) := by
  let A := S.filter fun p => p∣x i ∧ p^(3*d) ≤ (x i)^(d+1)
  rw [hw S i]
  change (∑ p ∈ A, ((p:ℝ)-1)⁻¹) ≤ _
  rcases A.eq_empty_or_nonempty with empty|⟨p,e⟩
  · rw [empty,sum_empty]
    exact mul_nonneg (by positivity) (add_nonneg
      (row_nonneg hw (fun _ hp => kp hk hp) _) (row_nonneg hw (fun _ hp => kp hk hp) _))
  have get (r : ℕ) (hr : r∈A) := f r (mem_filter.mp hr).1 (mem_filter.mp hr).2.1
  rw [sum_eq_single_of_mem p e]
  · exact payment h hk hw z a (get p e)
  intro q hq ne
  exact (ne (one_mark z (get q hq) (get p e) (Nat.zero_lt_of_lt (h.2.1 i)).ne'
    b (h.2.2.2.2 i) (next_ok h i))).elim

lemma sum_rows {x : ℕ → ℕ} {d : ℕ} {W : Finset ℕ → ℕ → ℝ} (hw : ∀ S i, W S i =
      ∑ p∈S with p∣x i ∧ p^(3*d) ≤ (x i)^(d+1), ((p:ℝ)-1)⁻¹)
    {J : Finset ℕ} {S : ℕ → Finset ℕ} (i : ℕ)
    (dis : (↑J : Set ℕ).PairwiseDisjoint S) :
    (∑ j ∈ J, W (S j) i) = W (J.biUnion S) i := by
  simp only [hw,sum_filter]
  exact (sum_biUnion dis).symm

lemma two_rows {H N : ℕ} {f : ℕ → ℝ} (p : ∀ i, 0≤f i) :
    (∑ i ∈ Ico H (N-1), (f i+f (i+1))) ≤ 2*(∑ i ∈ Ico H N, f i) := by
  rw [sum_add_distrib,sum_Ico_add' f H (N-1) 1,two_mul]
  by_cases a : N=0
  · simp [a]
  apply add_le_add <;> apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => p i)
  all_goals intro i hi; simp only [mem_Ico] at *; omega

/- Weighted packing inequality for disjoint bands of seventh powers. -/

theorem packed {x : ℕ → ℕ}
    (h : StrictMono x ∧ (∀ i, 1<x i) ∧ (∀ i, x (i+1)+1=σ 1 (x i)) ∧
      (∀ i, ¬IsSquare (x i)) ∧ (∀ i, ∀ A B : ℕ, x i=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ)))
    {d H N L : ℕ} {v : ℕ → ℕ → ℕ} (hv : ∀ t p, v t p =
      ((range t).filter fun i => p∣x i ∧ p^(3*d) ≤ (x i)^(d+1)).card)
    {K : ℕ → ℕ → Finset ℕ} (hk : ∀ t Y, K t Y =
      (Nat.primesLE t).filter (fun p => p%12≠7 ∨ p^7≤Y))
    {T : ℕ → Finset ℕ → ℝ} (ht : ∀ t S, T t S =
      ∑ p∈S, (v t p:ℝ)*((p:ℝ)-1)⁻¹)
    {J : Finset ℕ} {t : ℕ → ℕ} {S : ℕ → Finset ℕ}
    (z : 27≤x H ∧ 3≤H ∧ 0<L ∧ L^21≤x H ∧
      x N*L^7≤H^7 ∧ x N^7≤x H^8 ∧ x N^3*L^7≤x H^4)
    (lo : ∀ j∈J, H ≤ t j) (up : ∀ j∈J, t j < N)
    (dis : (↑J : Set ℕ).PairwiseDisjoint S)
    (pr : ∀ j∈J, ∀ p∈S j, p.Prime ∧ p%12=7 ∧ x H < p^7 ∧ p^7≤x N ∧ x (t j) < p^7*L) (le : H≤N) :
    (∑ j∈J, (T (t j) (S j) - T H (S j))) ≤
      4*(L:ℝ)*(T N (K H (x H))-T H (K H (x H))) := by
  let W := fun (S : Finset ℕ) (i : ℕ) =>
    ∑ p∈S with p∣x i ∧ p^(3*d) ≤ (x i)^(d+1), ((p:ℝ)-1)⁻¹
  have hw : ∀ S i, W S i =
      ∑ p∈S with p∣x i ∧ p^(3*d) ≤ (x i)^(d+1), ((p:ℝ)-1)⁻¹ := fun _ _ => rfl
  have point (i : ℕ) (hi : i∈Ico H (N-1)) :
      (∑ j∈J, if i < t j then W (S j) i else 0) ≤
      2*(L:ℝ) * (W (K H (x H)) i + W (K H (x H)) (i+1)) := by
    have l := mem_Ico.mp hi
    have ds : (↑(J.filter (fun j => i < t j)) : Set ℕ).PairwiseDisjoint S :=
      fun _ hj _ hn ne => dis (mem_filter.mp hj).1 (mem_filter.mp hn).1 ne
    rw [←sum_filter,sum_rows hw _ ds]
    apply one_row h hk hw z (h.1.monotone l.1) (h.1.monotone (by omega))
    intro p hp dv
    obtain ⟨j,hj,e⟩ := mem_biUnion.mp hp
    obtain ⟨m,f⟩ := mem_filter.mp hj
    obtain ⟨a,b,g,r,y⟩ := pr j m p e
    exact ⟨a,b,dv,g,r,(h.1 f).trans y⟩
  have swap := visits_rows hv ht hw
  have eq : ∀ j ∈ J, T (t j) (S j)-T H (S j) =
      ∑ i∈Ico H (N-1), if i < t j then W (S j) i else 0 := by
    intro j m
    rw [swap,swap,←sum_Ico_eq_sub _ (lo j m),←sum_filter]
    have f : (Ico H (N-1)).filter (fun i => i < t j) = Ico H (t j) := by
      ext a
      simp only [mem_filter,mem_Ico]
      have g := up j m
      omega
    rw [f]
  rw [sum_congr rfl eq,sum_comm]
  apply (sum_le_sum point).trans
  rw [←mul_sum,swap,swap,←sum_Ico_eq_sub _ le]
  have r := two_rows (H:=H) (N:=N) (f:=W (K H (x H)))
    (fun _ => row_nonneg hw (fun _ hp => kp hk hp) _)
  exact (mul_le_mul_of_nonneg_left r (by positivity : 0≤2*(L:ℝ))).trans_eq (by ring)

/- Choose a band of small total cost from well separated endpoint heights. -/

theorem choose_time {x : ℕ → ℕ}
    (h : StrictMono x ∧ (∀ i, 1<x i) ∧ (∀ i, x (i+1)+1=σ 1 (x i)) ∧
      (∀ i, ¬IsSquare (x i)) ∧ (∀ i, ∀ A B : ℕ, x i=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ)))
    {d H N L : ℕ} {v : ℕ → ℕ → ℕ} (hv : ∀ t p, v t p =
      ((range t).filter fun i => p∣x i ∧ p^(3*d) ≤ (x i)^(d+1)).card)
    {K : ℕ → ℕ → Finset ℕ} (hk : ∀ t Y, K t Y =
      (Nat.primesLE t).filter (fun p => p%12≠7 ∨ p^7≤Y))
    {T : ℕ → Finset ℕ → ℝ} (ht : ∀ t S, T t S =
      ∑ p∈S, (v t p:ℝ)*((p:ℝ)-1)⁻¹)
    {J : Finset ℕ} {t : ℕ → ℕ}
    (z : 27≤x H ∧ 3≤H ∧ 0<L ∧ L^21≤x H ∧
      x N*L^7≤H^7 ∧ x N^7≤x H^8 ∧ x N^3*L^7≤x H^4)
    (lo : ∀ j∈J, H ≤ t j) (up : ∀ j∈J, t j < N)
    (u : ∀ j∈J, x H * L ≤ x (t j))
    (a : ∀ j∈J, ∀ k∈J, j < k → x (t j)*L ≤ x (t k))
    (jp : J.Nonempty)
    (small : 4*(L:ℝ)*(T N (K H (x H))-T H (K H (x H))) ≤ J.card) :
    ∃ j∈J, T (t j) (K (t j) (x (t j))) ≤ 86 + T (t j) (K (t j) (x (t j)/L)) := by
  let S := fun j => K (t j) (x (t j)) \ K (t j) (x (t j)/L)
  have lp := z.2.2.1
  have band (j p : ℕ) (e : p∈S j) :
      p.Prime ∧ p%12=7 ∧ p^7≤x (t j) ∧ x (t j) < p^7*L := by
    obtain ⟨m,b⟩ := mem_sdiff.mp e
    have pr := kp hk m
    rw [hk] at m b
    obtain ⟨n,g⟩ := mem_filter.mp m
    have f : ¬(p%12≠7 ∨ p^7≤x (t j)/L) := fun r => b (mem_filter.mpr ⟨n,r⟩)
    push Not at f
    exact ⟨pr,f.1,g.resolve_left (by simp [f.1]),(Nat.div_lt_iff_lt_mul lp).mp f.2⟩
  have dd (i : ℕ) (hi : i∈J) (j : ℕ) (hj : j∈J) (lt : i<j) :
      Disjoint (S i) (S j) := by
    refine disjoint_left.mpr ?_
    intro p p1 p2
    obtain ⟨_,_,l,_⟩ := band i p p1
    have f := (band j p p2).2.2.2
    exact f.not_ge ((Nat.mul_le_mul_right _ l).trans (a i hi j hj lt))
  have dis : (↑J : Set ℕ).PairwiseDisjoint S := by
    intro i hi j hj ne
    rcases ne.lt_or_gt with r|r
    · exact dd i hi j hj r
    exact (dd j hj i hi r).symm
  have prime (j : ℕ) (hj : j∈J) (p : ℕ) (hp : p∈S j) :
      p.Prime ∧ p%12=7 ∧ x H < p^7 ∧ p^7≤x N ∧ x (t j) < p^7*L := by
    obtain ⟨pr,r,l,f⟩ := band j p hp
    exact ⟨pr,r,lt_of_mul_lt_mul_right ((u j hj).trans_lt f) (Nat.zero_le _),
      l.trans (h.1 (up j hj)).le,f⟩
  obtain ⟨k,m⟩ := jp
  have le := (lo k m).trans (up k m).le
  have f := (packed h hv hk ht z lo up dis prime le).trans (small.trans_eq
    (show (J.card:ℝ)=∑ _j∈J, (1:ℝ) by simp))
  obtain ⟨j,hj,e⟩ := exists_le_of_sum_le ⟨k,m⟩ f
  have w : T H (S j) ≤ 85 := by
    apply early h hv ht
    intro p hp
    obtain ⟨pr,r,l,_⟩ := prime j hj p hp
    exact ⟨pr,r,l⟩
  refine ⟨j,hj,?_⟩
  have eq : T (t j) (S j) = T (t j) (K (t j) (x (t j))) -
      T (t j) (K (t j) (x (t j)/L)) := by
    simp only [ht,S]
    exact sum_sdiff_eq_sub (nest hk le_rfl (Nat.div_le_self ..))
  linarith only [e,w,eq]

/- Wide separation in time is enough for the packing argument. -/

lemma height_gap {x : ℕ → ℕ} {j k L U : ℕ} (lp : L≤U) (g : 343≤U)
    (v : x j ≤ j^3*U) (w : k^3 ≤ 343*x k) (a : j*U ≤ k) :
    x j * L ≤ x k := by
  apply le_of_mul_le_mul_left _ (by decide : 0 < (343:ℕ))
  apply le_trans _ w
  apply le_trans _ (Nat.pow_le_pow_left a 3)
  rw [mul_pow]
  have t := Nat.mul_le_mul (Nat.mul_le_mul g (le_refl U)) lp
  calc
    _ ≤ 343*(j^3*U*L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ v)
    _ = j^3*(343*U*L) := by ring
    _ ≤ j^3*U^3 := Nat.mul_le_mul_left _ (by simpa only [pow_succ,pow_zero,one_mul] using t)

lemma easy_zone {G X Y L : ℕ} (g : 343≤G) (l : L≤G) (p : 0<L)
    (a : (G^30)^3 ≤ 343*X) (b : Y≤(G^32)^3*G) :
    27≤X ∧ 3≤(G^30) ∧ 0<L ∧ L^21≤X ∧
      Y*L^7≤(G^30)^7 ∧ Y^7≤X^8 ∧ Y^3*L^7≤X^4 := by
  have gp : 0<G := by omega
  have x : G^89≤X := by
    apply le_of_mul_le_mul_left _ (by decide : 0 < (343:ℕ))
    apply le_trans _ a
    rw [←pow_mul,show 30*3=89+1 by decide,pow_succ,mul_comm 343]
    exact Nat.mul_le_mul_left _ g
  have y : Y≤G^97 := b.trans_eq (by rw [←pow_mul]; rfl)
  have lb : 343^3 ≤ X :=
    (Nat.pow_le_pow_left g 3).trans ((Nat.pow_le_pow_right gp (by decide : 3≤89)).trans x)
  have gap : Y ≤ X * G^8 := y.trans (by
    rw [show (97:ℕ)=89+8 by decide,pow_add]
    exact Nat.mul_le_mul_right _ x)
  refine ⟨by omega,(show 3≤G by omega).trans (Nat.le_self_pow (by decide) _),p,
    (Nat.pow_le_pow_left l _).trans ((Nat.pow_le_pow_right gp (by decide : 21≤89)).trans x),?_,?_,?_⟩
  · apply (Nat.mul_le_mul y (Nat.pow_le_pow_left l 7)).trans
    rw [←pow_add,←pow_mul]
    exact Nat.pow_le_pow_right gp (by decide)
  · apply (Nat.pow_le_pow_left gap 7).trans
    rw [mul_pow,pow_succ X 7,←pow_mul]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right gp (by decide : 8*7 ≤ 89)).trans x)
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left gap 3) (Nat.pow_le_pow_left l 7)).trans
  rw [mul_pow,pow_succ X 3,mul_assoc,←pow_mul,←pow_add]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right gp (by decide : 8*3+7 ≤ 89)).trans x)

/- Apply packing on a grid of R times between the thirtieth and thirty-second powers. -/

theorem spaced {x : ℕ → ℕ}
    (h : StrictMono x ∧ (∀ i, 1<x i) ∧ (∀ i, x (i+1)+1=σ 1 (x i)) ∧
      (∀ i, ¬IsSquare (x i)) ∧ (∀ i, ∀ A B : ℕ, x i=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ)))
    {d L U R G H N : ℕ} {v : ℕ → ℕ → ℕ} (hv : ∀ t p, v t p =
      ((range t).filter fun i => p∣x i ∧ p^(3*d) ≤ (x i)^(d+1)).card)
    {K : ℕ → ℕ → Finset ℕ} (hk : ∀ t Y, K t Y =
      (Nat.primesLE t).filter (fun p => p%12≠7 ∨ p^7≤Y))
    {T : ℕ → Finset ℕ → ℝ} (ht : ∀ t S, T t S =
      ∑ p∈S, (v t p:ℝ)*((p:ℝ)-1)⁻¹)
    (l : 0<L) (lu : L≤U) (us : 343≤U) (rp : 0<R)
    (grid : G=U^R) (hg : H=G^30) (ng : N=G^32)
    (cap : ∀ j, H≤j → j≤N → x j ≤ j^3*U)
    (few : 4*(L:ℝ)*(T N (K H (x H))-T H (K H (x H))) ≤ R) :
    ∃ j, H≤j ∧ j≤N ∧ j≤x j/L ∧ T j (K j (x j)) ≤ 86+T j (K j (x j/L)) := by
  have ug : U≤G := (Nat.le_self_pow rp.ne' U).trans_eq grid.symm
  have up : 1<U := by omega
  have gp : 0<G := by omega
  have gh : G≤H := (Nat.le_self_pow (by decide : 30 ≠ 0) G).trans_eq hg.symm
  have hn : H≤N := by rw [ng,hg]; exact Nat.pow_le_pow_right gp (by decide)
  let t := fun j : ℕ => G^31*U^j
  have big (j : ℕ) : H*U ≤ t j := by
    rw [hg]
    exact (Nat.mul_le_mul_left _ ug).trans (Nat.le_mul_of_pos_right (G^31)
      (pow_pos (by omega : 0<U) j))
  have lo (j : ℕ) : H≤t j := (Nat.le_mul_of_pos_right _ (by omega : 0<U)).trans (big j)
  have hi (j : ℕ) (m : j∈range R) : t j < N := by
    have f := Nat.pow_lt_pow_right up (mem_range.mp m)
    rw [←grid] at f
    rw [ng,pow_succ]
    exact Nat.mul_lt_mul_of_pos_left f (pow_pos gp _)
  have zone : 27≤x H ∧ 3≤H ∧ 0<L ∧ L^21≤x H ∧
      x N*L^7≤H^7 ∧ x N^7≤x H^8 ∧ x N^3*L^7≤x H^4 := by
    have a := cubic h H
    have b := (cap _ hn le_rfl).trans (Nat.mul_le_mul_left _ ug)
    rw [hg] at a ⊢
    rw [ng] at b ⊢
    exact easy_zone (us.trans ug) (lu.trans ug) l a b
  have u (j : ℕ) (_m : j∈range R) : x H * L ≤ x (t j) :=
    height_gap lu us (cap _ le_rfl hn) (cubic h _) (big j)
  have a (i : ℕ) (m : i∈range R) (j : ℕ) (_q : j∈range R) (ij : i<j) :
      x (t i)*L ≤ x (t j) := by
    apply height_gap lu us (cap _ (lo i) (hi i m).le) (cubic h _)
    unfold t
    rw [mul_assoc,←pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ij)
  obtain ⟨j,m,c⟩ := choose_time h hv hk ht zone (fun j _ => lo j) hi u a
    (nonempty_range_iff.mpr rp.ne') (by rw [card_range]; exact few)
  refine ⟨t j,lo j,(hi j m).le,(Nat.le_div_iff_mul_le l).mpr ?_,c⟩
  have vs := ug.trans (gh.trans (lo j))
  apply le_of_mul_le_mul_left _ (by decide : 0<(343:ℕ))
  apply le_trans _ (cubic h (t j))
  rw [←mul_assoc]
  exact (Nat.mul_le_mul (Nat.mul_le_mul (us.trans vs) (le_refl _))
    (lu.trans vs)).trans_eq (by ring)

/- Sandwich the visit cost and recover a nearly cubic upper bound for the values. -/

lemma loglog_mono {j N : ℕ} (jp : 1<j) (le : j≤N) : log (log j) ≤ log (log N) :=
  log_le_log (log_pos (by exact_mod_cast jp))
    (log_le_log (by exact_mod_cast Nat.zero_lt_of_lt jp) (by exact_mod_cast le))

lemma solve_height {t v D : ℝ} (l : 4≤t) (p : 0≤D)
    (a : v ≤ D + 7/2 * (3/4 * t + 1/28*v) + v/t) : v ≤ 3*t+2*D+6 := by
  by_contra! high
  have tp : 0<t := by linarith
  have low : 0 < v-3*t := by linarith
  have h' := (div_le_iff₀ tp).mpr (show v ≤ (3+(v-3*t)/4)*t by
    nlinarith [mul_nonneg low.le (sub_nonneg.mpr l)])
  linarith


lemma base_price {x : ℕ → ℕ}
    (h : StrictMono x ∧ (∀ i, 1<x i) ∧ (∀ i, x (i+1)+1=σ 1 (x i)) ∧
      (∀ i, ¬IsSquare (x i)) ∧ (∀ i, ∀ A B : ℕ, x i=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ))) {C P : ℝ} {j : ℕ} (l : 4≤log j)
    (a : log (x j) ≤ C + P + log (x j)/log j) :
    21/8*log j + 1/8*log (x j) - (C+log 343+3) ≤ P := by
  have tp : 0<log j := by linarith
  have jp : 0<j := Nat.pos_of_ne_zero (by intro e; norm_num [e] at l)
  have xp := Nat.zero_lt_of_lt (h.2.1 j)
  have u := log_le_log (by positivity : 0 < (j:ℝ)^3)
    (by exact_mod_cast cubic h j : (j:ℝ)^3 ≤ 343*x j)
  rw [log_mul (by positivity) (by positivity),log_pow] at u
  norm_num at u
  have q := (div_le_iff₀ tp).mpr (show 1 ≤ 1/4 * log j by linarith)
  have b : 0≤7/8-1/log j := by linarith
  have c : 7/8-1/log j≤1 := by linarith [show 0<1/log j by positivity]
  have v := mul_le_mul_of_nonneg_left u b
  have g := mul_le_mul_of_nonneg_right c (show 0≤log 343 by positivity)
  have e : 1/log j*log j=1 := one_div_mul_cancel tp.ne'
  linarith only [v,g,e,a,show 1/log j*log (x j)=log (x j)/log j by ring]

lemma cap_price {x : ℕ → ℕ}
    (h : StrictMono x ∧ (∀ i, 1<x i) ∧ (∀ i, x (i+1)+1=σ 1 (x i)) ∧
      (∀ i, ¬IsSquare (x i)) ∧ (∀ i, ∀ A B : ℕ, x i=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ))) {M j U : ℕ} {C δ P : ℝ}
    (l : 4≤log j) (p : 1≤log (log M)) (c : C≤log (log M)) (dl : δ<1/8)
    (up : 0<U) (u : 12*log (log M) ≤ log U)
    (a : log (x j) ≤ C + P + log (x j)/log j)
    (b : P ≤ 21/8*log j + 1/8*log (x j) + δ*log (log M)) :
    x j ≤ j^3*U := by
  have v : δ*log (log M) ≤ log (log M) :=
    mul_le_of_le_one_left (by linarith) (by linarith)
  have y := solve_height (v:=log (x j)) (D:=2*log (log M)) l (by linarith) (by linarith)
  have jp : 0<j := Nat.pos_of_ne_zero (by intro e; norm_num [e] at l)
  have xp := Nat.zero_lt_of_lt (h.2.1 j)
  have t : log (x j) ≤ log ((j^3*U:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow]
    norm_num
    linarith only [p,y,u]
  exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp t

/- Monotonicity of positive excess transfers a bound to every smaller window on the grid. -/

lemma window {x : ℕ → ℕ}
    (h : StrictMono x ∧ (∀ i, 1<x i) ∧ (∀ i, x (i+1)+1=σ 1 (x i)) ∧
      (∀ i, ¬IsSquare (x i)) ∧ (∀ i, ∀ A B : ℕ, x i=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ)))
    {d H N M J : ℕ} {a b r δ : ℝ} {v : ℕ → ℕ → ℕ} (hv : ∀ t p, v t p =
      ((range t).filter fun i => p∣x i ∧ p^(3*d) ≤ (x i)^(d+1)).card)
    {K : ℕ → ℕ → Finset ℕ} (hk : ∀ t Y, K t Y =
      (Nat.primesLE t).filter (fun p => p%12≠7 ∨ p^7≤Y))
    {T : ℕ → Finset ℕ → ℝ} (ht : ∀ t S, T t S =
      ∑ p∈S, (v t p:ℝ)*((p:ℝ)-1)⁻¹)
    (pc : ∀ t, J≤t → ∀ Y : ℕ, t≤Y → ∀ w : ℕ → ℕ,
      (∑ p∈K t Y, max 0 ((w p:ℝ)-7/2*log p-b)*((p:ℝ)-1)⁻¹) ≤ r*log (log t) →
      (∑ p∈K t Y, (w p:ℝ)*((p:ℝ)-1)⁻¹) ≤ 21/8*log t + 1/8*log Y + δ*log (log t))
    (e : (∑ p∈K M (x M), max 0 ((v M p:ℝ)-7/2*log p-b)*((p:ℝ)-1)⁻¹) ≤ a*log (log M))
    (low : J≤H) (size : N≤M) (hp : 1<H) (rp : 0≤r) (dp : 0≤δ)
    (al : a*log (log M) ≤ r*log (log H)) :
    ∀ t, H≤t → t≤N → ∀ Y, t≤Y → Y≤x t → ∀ j, j≤N →
      T j (K t Y) ≤ 21/8*log t + 1/8*log Y + δ*log (log M) := by
  intro t ht' tu Y ty yt j ju
  have tm := tu.trans size
  have sub := nest hk tm (yt.trans (h.1.monotone tm))
  have le : ∀ p, v j p ≤ v M p := by
    intro p
    rw [hv,hv]
    exact card_le_card (filter_subset_filter _ (range_mono (ju.trans size)))
  have e' : (∑ p∈K t Y, max 0 ((v j p:ℝ)-7/2*log p-b)*((p:ℝ)-1)⁻¹) ≤ r*log (log t) := by
    apply le_trans _ (e.trans (al.trans (mul_le_mul_of_nonneg_left (loglog_mono hp ht') rp)))
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ =>
      max 0 ((v M p:ℝ)-7/2*log p-b)*((p:ℝ)-1)⁻¹) sub
      (fun _ m _ => mul_nonneg (le_max_left ..) (charges (kp hk m)).1.le))
    apply sum_le_sum
    intro p m
    apply mul_le_mul_of_nonneg_right _ (charges (kp hk m)).1.le
    exact max_le_max le_rfl (sub_le_sub (sub_le_sub (Nat.cast_le.mpr (le p)) le_rfl) le_rfl)
  rw [ht]
  apply (pc _ (low.trans ht') _ ty (v j) e').trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (loglog_mono (hp.trans_le ht') tm) dp)

lemma squeeze {x : ℕ → ℕ}
    (h : StrictMono x ∧ (∀ i, 1<x i) ∧ (∀ i, x (i+1)+1=σ 1 (x i)) ∧
      (∀ i, ¬IsSquare (x i)) ∧ (∀ i, ∀ A B : ℕ, x i=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ))) {C δ : ℝ} {j L M : ℕ} {P Q : ℝ}
    (l : 4≤log j) (lp : 0<L) (size : j≤x j/L) (jp : 1<j)
    (a : log (x j) ≤ C + P + log (x j)/log j)
    (w : P ≤ 86+Q)
    (u : Q ≤ 21/8*log j + 1/8*log (x j/L:ℕ) + δ*log (log M)) :
    log L/8 ≤ C+log 343+89+δ*log (log M) := by
  have yp := (Nat.zero_lt_of_lt jp).trans_le size
  have low := log_le_log (by positivity : 0 < ((x j/L:ℕ):ℝ)*L)
    (by exact_mod_cast Nat.div_mul_le_self (x j) L : ((x j/L:ℕ):ℝ)*L ≤ x j)
  rw [log_mul (by positivity) (by positivity)] at low
  linarith only [low,w,u,base_price h l a]

/- At some grid point shrinking the cutoff forces a quantitative restriction on the mesh. -/

theorem limit_on_mesh {x : ℕ → ℕ}
    (h : StrictMono x ∧ (∀ i, 1<x i) ∧ (∀ i, x (i+1)+1=σ 1 (x i)) ∧
      (∀ i, ¬IsSquare (x i)) ∧ (∀ i, ∀ A B : ℕ, x i=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ)))
    {d L U R G H N M : ℕ} {C δ : ℝ} {v : ℕ → ℕ → ℕ} (hv : ∀ t p, v t p =
      ((range t).filter fun i => p∣x i ∧ p^(3*d) ≤ (x i)^(d+1)).card)
    {K : ℕ → ℕ → Finset ℕ} (hk : ∀ t Y, K t Y =
      (Nat.primesLE t).filter (fun p => p%12≠7 ∨ p^7≤Y))
    {T : ℕ → Finset ℕ → ℝ} (ht : ∀ t S, T t S =
      ∑ p∈S, (v t p:ℝ)*((p:ℝ)-1)⁻¹)
    (c : ∀ t : ℕ, 1<t → log (x t) ≤ C + T t (K t (x t)) + log (x t)/log t)
    (top : ∀ t, H≤t → t≤N → ∀ Y, t≤Y → Y≤x t → ∀ j, j≤N →
      T j (K t Y) ≤ 21/8*log t + 1/8*log Y + δ*log (log M))
    (l : 0<L) (lu : L≤U) (us : 343≤U) (rp : 0<R)
    (grid : G=U^R) (hg : H=G^30) (ng : N=G^32)
    (lg : 4≤log H) (p : 1≤log (log M)) (cl : C+log 343+3≤log (log M))
    (dl : δ<1/8) (u : 12*log (log M) ≤ log U)
    (space : 12*log (log M)*L ≤ R) :
    log L/8 ≤ C+log 343+89+δ*log (log M) := by
  have hp : 1<H := by
    have gu := (Nat.le_self_pow rp.ne' U).trans_eq grid.symm
    have gh := (Nat.le_self_pow (by decide : 30≠0) G).trans_eq hg.symm
    omega
  have hn : H≤N := by
    rw [hg,ng]
    have ug := (Nat.le_self_pow rp.ne' U).trans_eq grid.symm
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have big (j : ℕ) (e : H≤j) : 4≤log j :=
    lg.trans (log_le_log (by positivity) (by exact_mod_cast e))
  have cap (j : ℕ) (e : H≤j) (f : j≤N) : x j ≤ j^3*U := by
    have b := top _ e f _ (h.1.id_le j) le_rfl _ f
    have cl' : C≤log (log M) := by linarith [log_nonneg (by norm_num : (1:ℝ)≤343)]
    exact cap_price h (big _ e) p cl' dl (by omega) u (c j (hp.trans_le e)) b
  have few : 4*(L:ℝ)*(T N (K H (x H))-T H (K H (x H))) ≤ R := by
    have g := top H le_rfl hn _ (h.1.id_le H) le_rfl N le_rfl
    have b := base_price h lg (c H hp)
    have s := mul_le_of_le_one_left (show 0≤log (log M) by linarith) (show δ≤1 by linarith)
    have r : T N (K H (x H))-T H (K H (x H)) ≤ 3*log (log M) := by
      linarith only [g,b,s,p,cl]
    linarith only [space,mul_le_mul_of_nonneg_right r (Nat.cast_nonneg L : (0:ℝ)≤L)]
  obtain ⟨j,e,f,y,w⟩ := spaced h hv hk ht l lu us rp grid hg ng cap few
  have jp := hp.trans_le e
  exact squeeze h (big j e) l y jp (c j jp) w (top j e f _ y (Nat.div_le_self ..) j f)

/- Two logarithms turn the grid of powers into an almost linear scale. -/

lemma log_lim : Tendsto (fun B : ℕ => log B) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma log_small {a : ℝ} (ha : 0<a) : ∀ᶠ B : ℕ in atTop, a*log B ≤ B := by
  have t := tendsto_natCast_atTop_atTop.eventually
    (isLittleO_log_id_atTop.bound (inv_pos.mpr ha))
  filter_upwards [t] with B h
  simp only [Real.norm_eq_abs,id_eq,abs_of_nonneg (Nat.cast_nonneg B : (0:ℝ)≤B),inv_mul_eq_div] at h
  rw [mul_comm]
  exact (le_div_iff₀ ha).mp ((le_abs_self _).trans h)

lemma enclose {f : ℕ → ℕ} (g : Tendsto f atTop atTop) {m J : ℕ} (b : f J ≤ m) :
    ∃ B : ℕ, J≤B ∧ f B ≤ m ∧ m < f (B+1) := by
  by_contra! e
  have all (B : ℕ) (le : J≤B) : f B ≤ m := by
    induction B,le using Nat.le_induction with
    | base => exact b
    | succ j old h => exact e j old h
  obtain ⟨B,hB,hg⟩ := ((eventually_ge_atTop J).and (g.eventually_gt_atTop m)).exists
  exact hg.not_ge (all B hB)

lemma scales (k : ℕ) {G : ℕ → ℕ} (hg : ∀ B, G B = (B^(20*(k+4)))^(B^(k+1))) :
    ∀ᶠ B : ℕ in atTop,
      ((k:ℝ)+1)*log B ≤ log (log ((G B:ℝ)^30)) ∧
      log (log ((G B:ℝ)^32)) ≤ ((k:ℝ)+3)*log B := by
  let F : ℝ := 32*(20*((k:ℝ)+4))
  have fp : 0<F := by unfold F; positivity
  filter_upwards [eventually_ge_atTop 343,log_lim.eventually_ge_atTop (log F),
    log_lim.eventually_ge_atTop 1] with B bp a h
  have lb : 0<log B := by linarith
  have bpos : 0<B := by omega
  let R := B^(k+1)
  have rp : 0<(R:ℝ) := by unfold R; positivity
  have q : log R = ((k:ℝ)+1)*log B := by simp [R,log_pow]
  constructor
  · have up : 1≤log (B^(20*(k+4)):ℕ) :=
      h.trans (log_le_log (by positivity) (by exact_mod_cast (Nat.le_self_pow
        (by omega : 20*(k+4) ≠ 0) B)))
    have u : (R:ℝ) ≤ log ((G B:ℝ)^30) := by
      rw [log_pow,hg,Nat.cast_pow (B^(20*(k+4))),log_pow]
      norm_num only [Nat.cast_ofNat]
      change (R:ℝ) ≤ 30*((R:ℝ)*log (B^(20*(k+4)):ℕ))
      nlinarith [mul_le_mul_of_nonneg_left up rp.le]
    exact q.ge.trans (log_le_log rp u)
  have l : log ((G B:ℝ)^32) = (R:ℝ)*F*log B := by
    rw [hg]
    unfold R F
    simp only [Nat.cast_pow,log_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    ring
  rw [l,log_mul (by positivity) lb.ne',log_mul rp.ne' fp.ne',q]
  linarith only [a,log_le_self lb.le]

lemma grid_size {a r δ : ℝ} (al : a<r) (dl : δ<1/8) :
    ∃ k : ℕ, a*((k:ℝ)+4) ≤ r*((k:ℝ)+1) ∧ δ*((k:ℝ)+4) < (k:ℝ)/8 := by
  obtain ⟨k,w⟩ := exists_nat_gt (max ((4*a-r)/(r-a)) (4*δ/(1/8-δ)))
  obtain ⟨e,f⟩ := max_lt_iff.mp w
  refine ⟨k,?_,?_⟩
  · linarith only [(div_lt_iff₀ (sub_pos.mpr al)).mp e]
  linarith only [(div_lt_iff₀ (sub_pos.mpr dl)).mp f]

/- Bracket every sufficiently large endpoint by two successive integer grids. -/

theorem bracket (k : ℕ) (C : ℝ) (J : ℕ) :
    ∀ᶠ M : ℕ in atTop, ∃ B G : ℕ, G = (B^(20*(k+4)))^(B^(k+1)) ∧
    343≤B ∧ C<log B ∧ J≤G^30 ∧ 4≤log (G^30:ℕ) ∧ G^32 ≤ M ∧
    ((k:ℝ)+1)*log B ≤ log (log (G^30:ℕ)) ∧ log (log M) ≤ ((k:ℝ)+4)*log B ∧
    12*(((k:ℝ)+4)*log B) ≤ B := by
  let g := fun B : ℕ => (B^(20*(k+4)))^(B^(k+1))
  let f := fun B : ℕ => (g B)^32
  have big (B : ℕ) (b : 343≤B) : B ≤ g B := by
    have p : 0<B := by omega
    exact (Nat.le_self_pow (by omega : 20*(k+4)≠0) B).trans
      (Nat.le_self_pow (pow_pos p (k+1)).ne' _)
  have lim : Tendsto f atTop atTop := by
    apply tendsto_atTop_mono' _ _ tendsto_id
    filter_upwards [eventually_ge_atTop 343] with B b
    exact (big B b).trans (Nat.le_self_pow (by decide) _)
  obtain ⟨D,e⟩ := eventually_atTop.mp ((scales k (G:=g) (fun _ => rfl)).and
    ((eventually_ge_atTop 343).and ((eventually_ge_atTop J).and
    ((log_lim.eventually_gt_atTop C).and ((log_lim.eventually_ge_atTop 4).and
    ((log_lim.eventually_ge_atTop (((k:ℝ)+3)*log 2)).and
    (log_small (by positivity : 0<12*((k:ℝ)+4)))))))))
  filter_upwards [eventually_ge_atTop (f D),eventually_gt_atTop 1] with M d mp
  obtain ⟨B,b,h,t⟩ := enclose lim d
  obtain ⟨⟨a,_⟩,bp,bj,u,v,w,l⟩ := e B b
  have y := (big B bp).trans (Nat.le_self_pow (by decide : 30≠0) _)
  refine ⟨B,g B,rfl,bp,u,bj.trans y,v.trans (log_le_log (by positivity)
    (by exact_mod_cast y)),h,?_,?_,by simpa only [mul_assoc] using l⟩
  · rw [Nat.cast_pow]
    exact a
  apply le_trans (loglog_mono mp t.le)
  unfold f
  rw [Nat.cast_pow]
  apply ((e _ (show D≤B+1 by omega)).1.2).trans
  have lb : log ((B+1:ℕ):ℝ) ≤ log B + log 2 := by
    rw [←log_mul (by positivity) (by positivity)]
    apply log_le_log (by positivity)
    exact_mod_cast (show B+1 ≤ B*2 by omega)
  linarith only [w,mul_le_mul_of_nonneg_left lb (by positivity : 0≤(k:ℝ)+3)]

/- A small positive part cannot recur on arbitrarily long prefixes under the static estimate. -/

theorem forbidden {x : ℕ → ℕ}
    (h : StrictMono x ∧ (∀ i, 1<x i) ∧ (∀ i, x (i+1)+1=σ 1 (x i)) ∧
      (∀ i, ¬IsSquare (x i)) ∧ (∀ i, ∀ A B : ℕ, x i=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ)))
    {d J : ℕ} {C a b r δ : ℝ} {v : ℕ → ℕ → ℕ} (hv : ∀ t p, v t p =
      ((range t).filter fun i => p∣x i ∧ p^(3*d) ≤ (x i)^(d+1)).card)
    {K : ℕ → ℕ → Finset ℕ} (hk : ∀ t Y, K t Y =
      (Nat.primesLE t).filter (fun p => p%12≠7 ∨ p^7≤Y))
    {T : ℕ → Finset ℕ → ℝ} (ht : ∀ t S, T t S =
      ∑ p∈S, (v t p:ℝ)*((p:ℝ)-1)⁻¹)
    (c : ∀ t : ℕ, 1<t → log (x t) ≤ C + T t (K t (x t)) + log (x t)/log t)
    (pc : ∀ t, J≤t → ∀ Y : ℕ, t≤Y → ∀ w : ℕ → ℕ,
      (∑ p∈K t Y, max 0 ((w p:ℝ)-7/2*log p-b)*((p:ℝ)-1)⁻¹) ≤ r*log (log t) →
      (∑ p∈K t Y, (w p:ℝ)*((p:ℝ)-1)⁻¹) ≤ 21/8*log t + 1/8*log Y + δ*log (log t))
    (ap : 0≤a) (ar : a<r) (dp : 0≤δ) (dl : δ<1/8) :
    ∀ᶠ M : ℕ in atTop,
      a*log (log M) < ∑ p∈K M (x M), max 0 ((v M p:ℝ)-7/2*log p-b)*((p:ℝ)-1)⁻¹ := by
  obtain ⟨k,ka,kd⟩ := grid_size ar dl
  have t := tendsto_log_atTop.comp log_lim
  filter_upwards [bracket k ((C+log 343+89)/((k:ℝ)/8-δ*(k+4))) J,
    t.eventually_ge_atTop 1,t.eventually_ge_atTop (C+log 343+3)] with M y p cl
  obtain ⟨B,G,grid,bg,e,j,lg,ng,low,up,room⟩ := y
  have bp : 0<B := by omega
  have lp := log_pos (show (1:ℝ)<B by exact_mod_cast (show 1<B by omega))
  have rp := ap.trans ar.le
  have transfer : a*log (log M) ≤ r*log (log (G^30:ℕ)) := by
    linarith only [mul_le_mul_of_nonneg_left up ap,mul_le_mul_of_nonneg_left low rp,
      mul_le_mul_of_nonneg_right ka lp.le]
  have gp : 1<G^30 := by
    have g : B≤G := (Nat.le_self_pow (by omega : 20*(k+4)≠0) B).trans
      ((Nat.le_self_pow (pow_pos bp (k+1)).ne' _).trans_eq grid.symm)
    exact (show 1<G by omega).trans_le (Nat.le_self_pow (by decide) _)
  have us := bg.trans (Nat.le_self_pow (by omega : 20*(k+4)≠0) B)
  have u : 12*log (log M) ≤ log (B^(20*(k+4)):ℕ) := by
    rw [Nat.cast_pow,log_pow]
    push_cast
    linarith only [up,mul_pos (by positivity : 0<(k:ℝ)+4) lp]
  have space : 12*log (log M)*(B^k:ℕ) ≤ ((B^(k+1):ℕ):ℝ) := by
    rw [pow_succ,mul_comm (B^k),Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [room,up]) (by positivity)
  by_contra! small
  have win := window h hv hk ht pc small j ng gp rp dp transfer
  have lim := limit_on_mesh h hv hk ht c win (pow_pos bp k)
    (Nat.pow_le_pow_right bp (by omega : k≤20*(k+4))) us (pow_pos bp _) grid rfl rfl lg p cl dl u space
  rw [Nat.cast_pow,log_pow] at lim
  have bnd := (div_lt_iff₀ (sub_pos.mpr kd)).mp e
  linarith only [lim,bnd,mul_le_mul_of_nonneg_left up dp]

/- Combine the static inequality and the visit-frequency input on strict odd trajectories. -/

theorem stop {x : ℕ → ℕ}
    (h : StrictMono x ∧ (∀ i, 1<x i) ∧ (∀ i, x (i+1)+1=σ 1 (x i)) ∧
      (∀ i, ¬IsSquare (x i)) ∧ (∀ i, ∀ A B : ℕ, x i=A*B → A.Coprime B → A%12 ∈ ({0,1,4,9} : Finset ℕ))) (odd : ∀ i, Odd (x i)) (price : H1) (rare : H2) : False := by
  obtain ⟨d,dp,b,a,lo,hi,ap,al,w⟩ := rare x h.2.1 odd h.2.2.2.1 h.2.2.1 h.2.2.2.2
  obtain ⟨r,ar,rl⟩ := exists_between al
  obtain ⟨δ,δp,δl,q⟩ := price b r lo hi (ap.trans ar.le) rl
  obtain ⟨J,F⟩ := eventually_atTop.mp q
  let v := fun t p : ℕ => ((range t).filter fun i => p∣x i ∧ p^(3*d) ≤ (x i)^(d+1)).card
  let K := fun t Y : ℕ => (Nat.primesLE t).filter (fun p => p%12≠7 ∨ p^7≤Y)
  let T := fun (t : ℕ) (S : Finset ℕ) => ∑ p∈S, (v t p:ℝ)*((p:ℝ)-1)⁻¹
  have hv : ∀ t p, v t p = ((range t).filter fun i => p∣x i ∧ p^(3*d) ≤ (x i)^(d+1)).card :=
    fun _ _ => rfl
  have hk : ∀ t Y, K t Y = (Nat.primesLE t).filter (fun p => p%12≠7 ∨ p^7≤Y) :=
    fun _ _ => rfl
  have ht : ∀ t S, T t S = ∑ p∈S, (v t p:ℝ)*((p:ℝ)-1)⁻¹ := fun _ _ => rfl
  obtain ⟨C,c⟩ := budget h dp hv hk ht
  have f := forbidden h hv hk ht c (J:=J) (b:=b) F ap ar δp δl
  apply w
  filter_upwards [f] with M e
  exact not_le.mpr e

/- The unitary residues and nonsquare condition follow from the prime-power decomposition. -/

-- Adapted from the private even-factor lemma in the parent reduction, PR #262203.
lemma square_of_even_factors {m : ℕ} (hm : m ≠ 0)
    (he : ∀ q ∈ m.primeFactors, Even (m.factorization q)) : IsSquare m := by
  use ∏ q ∈ m.primeFactors, q ^ (m.factorization q / 2)
  rw [← pow_two, ← Finset.prod_pow]
  have prod : (∏ q ∈ m.primeFactors, q ^ m.factorization q) = m :=
    Nat.prod_factorization_pow_eq_self hm
  refine prod.symm.trans (Finset.prod_congr rfl ?_)
  intro q hq
  rw [← pow_mul]
  obtain ⟨j, hj⟩ := he q hq
  congr 1
  omega

lemma square_part {A B u : ℕ} (e : u^2=A*B) (cp : A.Coprime B) : IsSquare A := by
  by_cases z : A=0
  · subst A; exact ⟨0,rfl⟩
  apply square_of_even_factors z
  intro q hq
  have qp := Nat.prime_of_mem_primeFactors hq
  have nq : ¬q∣B := qp.coprime_iff_not_dvd.mp
    (cp.of_dvd_left (Nat.dvd_of_mem_primeFactors hq))
  have f := Nat.factorization_mul_apply_of_coprime (p:=q) cp
  rw [←e,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd nq,add_zero] at f
  exact ⟨u.factorization q,by omega⟩

lemma twelve {v : ℕ} (s : IsSquare v) : v%12∈({0,1,4,9} : Finset ℕ) := by
  obtain ⟨u,rfl⟩ := s
  rw [Nat.mul_mod]
  have b : ∀ t : Fin 12, (t.val*t.val)%12∈({0,1,4,9} : Finset ℕ) := by decide
  exact b ⟨u%12,Nat.mod_lt _ (by decide)⟩

lemma admissible {p u e A B : ℕ} (pr : p.Prime) (cl : p%12=1)
    (eq : p^e*u^2=A*B) (cp : A.Coprime B) :
    A%12∈({0,1,4,9} : Finset ℕ) := by
  have dv : p^e∣A*B := ⟨u^2,eq.symm⟩
  have nz := pow_pos pr.pos e
  by_cases t : p∣A
  · have pb := cp.of_dvd_left t
    obtain ⟨C,g⟩ := (pb.pow_left e).dvd_of_dvd_mul_right dv
    have s : u^2=C*B := by rw [g,mul_assoc] at eq; exact Nat.mul_left_cancel nz eq
    have q := twelve (square_part s (cp.of_dvd_left (g ▸ dvd_mul_left C (p^e))))
    have r : p^e ≡ 1^e [MOD 12] := Nat.ModEq.pow e (show p ≡ 1 [MOD 12] from cl)
    rw [one_pow] at r
    rw [g,(r.mul_right C : (p^e*C)%12=(1*C)%12),one_mul]
    exact q
  obtain ⟨C,g⟩ := ((pr.coprime_iff_not_dvd.mpr t).pow_left e).dvd_of_dvd_mul_left dv
  have s : u^2=A*C := by rw [g,mul_left_comm A] at eq; exact Nat.mul_left_cancel nz eq
  exact twelve (square_part s (cp.of_dvd_right (g ▸ dvd_mul_left C (p^e))))

lemma no_square {p u e : ℕ} (pr : p.Prime) (cp : p.Coprime u)
    (odd : Odd e) : ¬IsSquare (p^e*u^2) := by
  intro sqr
  obtain ⟨v,g⟩ := sqr
  rw [←sq] at g
  have f := Nat.factorization_mul_apply_of_coprime (p:=p) ((cp.pow_left e).pow_right 2)
  rw [g,pr.factorization_pow,Finsupp.single_eq_same,Nat.factorization_pow,Nat.factorization_pow,
    Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd (pr.coprime_iff_not_dvd.mp cp)] at f
  obtain ⟨j,hj⟩ := odd
  omega

/- Every geometric chain in the target yields a strict orbit satisfying the required conditions. -/

lemma proper {p u e : ℕ} (pr : p.Prime) (up : 0<u) (ep : 0<e)
    (v : 1<e ∨ 1<u) : p < p^e*u^2 := by
  rcases v with a|b
  · exact (show p < p^e by simpa using Nat.pow_lt_pow_right pr.one_lt a).trans_le
      (Nat.le_mul_of_pos_right _ (pow_pos up 2))
  exact (Nat.le_self_pow ep.ne' p).trans_lt
    (by
      simpa using Nat.mul_lt_mul_of_pos_left (one_lt_pow₀ b (by decide : (2:ℕ)≠0))
        (pow_pos pr.pos e))

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1.H2 := by
  intro price rare bad
  obtain ⟨p,e,u,z⟩ := bad
  let x := fun i => p i ^ e i * u i ^ 2
  have oe (i : ℕ) : Odd (e i) := by
    have a := (z i).2.2.1
    exact ⟨e i / 2,by omega⟩
  have lt (i : ℕ) : p i < x i := proper (z i).1 (z i).2.2.2.1.pos (oe i).pos
    (z i).2.2.2.2.2.1
  have pos (i : ℕ) : 1<x i := (z i).1.one_lt.trans (lt i)
  have st (i : ℕ) : x (i+1)+1=σ 1 (x i) := by
    obtain ⟨pr,_,_,_,cp,_,eq⟩ := z i
    unfold x
    rw [isMultiplicative_sigma.map_mul_of_coprime ((cp.pow_left _).pow_right 2),
      sigma_one_apply_prime_pow pr]
    exact eq
  have mono : StrictMono x := by
    apply strictMono_nat_of_lt_succ
    intro i
    have d : p i ∣ x i := dvd_mul_of_dvd_left (dvd_pow_self _ (oe i).pos.ne') _
    have g := divisor_gain d (z i).1.one_lt (lt i)
    rw [←st,Nat.add_sub_cancel] at g
    have pp := (z i).1.pos
    omega
  apply stop (x:=x) _ _ price rare
  · refine ⟨mono,pos,st,?_,?_⟩
    · intro i
      exact no_square (z i).1 (z i).2.2.2.2.1 (oe i)
    intro i A B eq cp
    exact admissible (z i).1 (z i).2.1 eq cp
  intro i
  have res := (z i).2.1
  have op : Odd (p i) := ⟨p i/2,by omega⟩
  exact op.pow.mul (z i).2.2.2.1.pow

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H2_R1

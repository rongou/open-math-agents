import OMAStatements.S_oeis_a394555

/-!
# A width obstruction and a smaller divisor test for A394555

Write D for the total number of prime factors with multiplicity, r for the
number of distinct factors, and p,q for the extreme primes of a powerful k.
If k belongs to A394555 and p<q, then p<2D(q-p) or p<2(D+1)^r.
For twin-prime support this implies p<2(D+1)^2. The proof compares two
different summands of degree D against a gap between possible monomial sizes.

For R=rad(k), X=k/R, the full sum is R times the sum of divisors of
R^(floor(log_p X)) up to X. This normalizes the same-support divisor
enumeration from @RobVanProd's earlier desk notes. The open step is to
find an admissible smooth-prefix certificate on a support passing the screen.
The second step, the universal normalization identity, is proved below.

Sources: https://oeis.org/A394555 and https://oeis.org/A383394 .
Registered statement by Sudharsan Rajendiran.
-/

namespace OMA.AchillesCluster
open OMA.S_oeis_a394555

/- The primes in a same-radical partial sum are tested after summing its terms. -/
/-- Prime support of the radical, as observed by @RobVanProd in the problem's desk notes. -/
theorem support_rad (k : ℕ) : (rad k).primeFactors = k.primeFactors :=
  Nat.primeFactors_prod_primeFactors k

theorem rad_positive (k : ℕ) : 0 < rad k := by
  simpa only [Nat.radical_eq_prod_primeFactors, rad] using Nat.radical_pos k

theorem support_eq {m k : ℕ} (h : rad m = rad k) : m.primeFactors=k.primeFactors := by
  simpa only [support_rad] using congrArg Nat.primeFactors h

theorem degree_interval {n p q : ℕ} (hn : 0 < n)
    (range : ∀ t ∈ n.primeFactors, p ≤ t ∧ t ≤ q) :
    p^n.primeFactorsList.length ≤ n ∧ n ≤ q^n.primeFactorsList.length := by
  constructor
  · simpa only [Nat.prod_primeFactorsList hn.ne'] using
      List.pow_card_le_prod n.primeFactorsList p (fun t ht =>
        (range t (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr ht)).1)
  · simpa only [Nat.prod_primeFactorsList hn.ne'] using
      List.prod_le_pow_card n.primeFactorsList q (fun t ht =>
        (range t (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr ht)).2)

/-- When every prefix term has at most D prime factors counted with multiplicity,
it divides the D-th power of the common radical. -/
private theorem bounded_divisor {m k D : ℕ} (hm : 0 < m) (h : rad m = rad k)
    (hd : m.primeFactorsList.length ≤ D) : m ∣ rad k ^ D := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro t e ht he
  by_cases hz : e=0
  · simp [hz]
  have tm := (dvd_pow_self t hz).trans he
  have mem : t ∈ k.primeFactors := (support_eq h) ▸ Nat.mem_primeFactors.mpr ⟨ht,tm,hm.ne'⟩
  have base : t ∣ rad k := Finset.dvd_prod_of_mem id mem
  have power := (ht.pow_dvd_iff_le_factorization hm.ne').mp he
  have deg : m.factorization t ≤ m.primeFactorsList.length := by
    rw [← Nat.primeFactorsList_count_eq]
    exact List.count_le_length
  exact (pow_dvd_pow_of_dvd base _).trans (pow_dvd_pow _ (power.trans (deg.trans hd)))

private theorem divisor_count {k D : ℕ} (hD : 0 < D) :
    (rad k ^ D).divisors.card ≤ (D+1)^k.primeFactors.card := by
  have rz := (rad_positive k).ne'
  have sq : Squarefree (rad k) := by
    simpa only [Nat.radical_eq_prod_primeFactors,rad] using (UniqueFactorizationMonoid.squarefree_radical (a:=k))
  rw [Nat.card_divisors (pow_ne_zero _ rz),Nat.primeFactors_pow _ hD.ne',support_rad]
  calc
    _ ≤ ∏ _t ∈ k.primeFactors, (D+1) := by
      apply Finset.prod_le_prod'
      intro t _
      have lim := sq.natFactorization_le_one (p:=t)
      rw [Nat.factorization_pow]
      simp only [Finsupp.smul_apply, smul_eq_mul]
      nlinarith
    _ = _ := by simp

/-- Count the possible prefix terms by exponent vectors before bounding their sum. -/
theorem mass_upper {k p q D : ℕ} (hp : 1 < p) (hD : 0 < D)
    (range : ∀ t ∈ k.primeFactors, p ≤ t ∧ t ≤ q)
    (cut : k < p^(D+1)) :
    (fun (k : ℕ) => ∑ n ∈ (fun (k : ℕ) => (Finset.Icc 1 k).filter (fun n => rad n = rad k)) k, n) k ≤ (D+1)^k.primeFactors.card * k := by
  let terms : ℕ → Finset ℕ := fun (k : ℕ) => (Finset.Icc 1 k).filter (fun n => rad n = rad k)
  let mass : ℕ → ℕ := fun (k : ℕ) => ∑ n ∈ terms k, n
  change mass k ≤ (D+1)^k.primeFactors.card * k
  have incl : terms k ⊆ (rad k ^ D).divisors := by
    intro m hm
    obtain ⟨mem,same⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1,hmk⟩ := Finset.mem_Icc.mp mem
    have lower := (degree_interval (n:=m) (by omega) (fun t ht =>
      range t ((support_eq same) ▸ ht))).1
    have degree : m.primeFactorsList.length ≤ D := by
      by_contra! h
      have bound := Nat.pow_le_pow_right (by omega : 0 < p) (show D+1 ≤ m.primeFactorsList.length by omega)
      omega
    exact Nat.mem_divisors.mpr ⟨bounded_divisor (by omega) same degree,pow_ne_zero _ (rad_positive k).ne'⟩
  calc
    mass k ≤ ∑ _m ∈ terms k, k := Finset.sum_le_sum fun m hm =>
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    _ = (terms k).card*k := by simp
    _ ≤ _ := Nat.mul_le_mul_right k ((Finset.card_le_card incl).trans (divisor_count hD))

end OMA.AchillesCluster

namespace OMA.AchillesCluster
open OMA.S_oeis_a394555

/-- Replacing one copy of a larger prime by a smaller prime preserves both support and
total degree when the removed prime occurs at least twice and the smaller one already occurs. -/
theorem neighboring_monomial {k p q : ℕ} (good : Powerful k) (hp : p ∈ k.primeFactors)
    (hq : q ∈ k.primeFactors) (lt : p < q) :
    ∃ m ∈ (fun (k : ℕ) => (Finset.Icc 1 k).filter (fun n => rad n = rad k)) k, m < k ∧ m.primeFactors = k.primeFactors ∧
      m.primeFactorsList.length = k.primeFactorsList.length := by
  let terms : ℕ → Finset ℕ := fun (k : ℕ) => (Finset.Icc 1 k).filter (fun n => rad n = rad k)
  change ∃ m ∈ terms k, m < k ∧ m.primeFactors = k.primeFactors ∧
          m.primeFactorsList.length = k.primeFactorsList.length
  obtain ⟨P,pdvd,c⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨Q,qdvd,_⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨s,shape⟩ := good.2 q Q qdvd
  subst k
  have sz : s ≠ 0 := by intro h; simp [h] at c
  have qs : q*s ≠ 0 := Nat.mul_ne_zero Q.ne_zero sz
  have pd : p ∣ s := (P.dvd_mul.mp pdvd).resolve_left fun h =>
    (Nat.ne_of_lt lt) ((Nat.prime_dvd_prime_iff_eq P Q).mp (P.dvd_of_dvd_pow h))
  let m := p*(q*s)
  have mpos : 0 < m := Nat.mul_pos P.pos (Nat.pos_of_ne_zero qs)
  have mlt : m < q^2*s := by
    simpa [m,pow_two,Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right lt (Nat.pos_of_ne_zero qs)
  have eq : m.primeFactors = (q^2*s).primeFactors := by
    have p0 : p ∈ s.primeFactors := Nat.mem_primeFactors.mpr ⟨P,pd,sz⟩
    ext t
    simp only [m,Nat.primeFactors_mul P.ne_zero qs,Nat.primeFactors_mul Q.ne_zero sz,
      Nat.primeFactors_mul (pow_ne_zero 2 Q.ne_zero) sz,Nat.primeFactors_pow q (by decide : 2 ≠ 0),
      P.primeFactors,Q.primeFactors,Finset.mem_union,Finset.mem_singleton]
    grind
  refine ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨mpos,mlt.le⟩,by simp [rad,eq]⟩,mlt,eq,?_⟩
  change ArithmeticFunction.cardFactors (p*(q*s)) = ArithmeticFunction.cardFactors (q^2*s)
  simp only [ArithmeticFunction.cardFactors_mul P.ne_zero qs,
    ArithmeticFunction.cardFactors_mul Q.ne_zero sz,
    ArithmeticFunction.cardFactors_mul (pow_ne_zero 2 Q.ne_zero) sz,
    ArithmeticFunction.cardFactors_pow, ArithmeticFunction.cardFactors_apply_prime P,
    ArithmeticFunction.cardFactors_apply_prime Q]
  omega

/-- Two distinct degree-D summands give the lower endpoint for the forbidden interval. -/
theorem mass_lower {k p q : ℕ} (good : Powerful k) (hp : p ∈ k.primeFactors)
    (hq : q ∈ k.primeFactors) (lt : p < q)
    (range : ∀ t ∈ k.primeFactors, p ≤ t ∧ t ≤ q) :
    2*p^k.primeFactorsList.length ≤ (fun (k : ℕ) => ∑ n ∈ (fun (k : ℕ) => (Finset.Icc 1 k).filter (fun n => rad n = rad k)) k, n) k := by
  let terms : ℕ → Finset ℕ := fun (k : ℕ) => (Finset.Icc 1 k).filter (fun n => rad n = rad k)
  let mass : ℕ → ℕ := fun (k : ℕ) => ∑ n ∈ terms k, n
  change 2*p^k.primeFactorsList.length ≤ mass k
  obtain ⟨m,mem,mlt,supp,deg⟩ := neighboring_monomial good hp hq lt
  have mpos := (Finset.mem_Icc.mp (Finset.mem_filter.mp mem).1).1
  have M := (degree_interval (n:=m) mpos (fun t ht => range t (supp ▸ ht))).1
  rw [deg] at M
  have K := (degree_interval good.1 range).1
  have kmem : k ∈ terms k := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨good.1,le_rfl⟩,rfl⟩
  change m ∈ terms k at mem
  have sub : ({m,k}:Finset ℕ) ⊆ terms k := by simp [Finset.insert_subset_iff,mem,kmem]
  have both := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun t : ℕ => t) sub (fun _ _ _ => Nat.zero_le _)
  have fresh : m ∉ ({k}:Finset ℕ) := by simpa using mlt.ne
  rw [Finset.sum_insert fresh,Finset.sum_singleton] at both
  change m+k ≤ mass k at both
  omega

/-- If S has support in [p,q], S cannot lie between the maximal value of a
degree-D monomial and the minimal value of a degree-(D+1) monomial. -/
theorem gap {s p q D : ℕ} (hs : 0 < s) (hp : 1 < p) (hq : 0 < q)
    (range : ∀ t ∈ s.primeFactors, p ≤ t ∧ t ≤ q) :
    s ≤ q^D ∨ p^(D+1) ≤ s := by
  have ends := degree_interval hs range
  by_cases h : s.primeFactorsList.length ≤ D
  · exact Or.inl (ends.2.trans (Nat.pow_le_pow_right hq h))
  · exact Or.inr ((Nat.pow_le_pow_right (by omega) (show D+1 ≤ s.primeFactorsList.length by omega)).trans ends.1)

/-- Every successful powerful input with two different primes obeys an effective separation
or small-prime alternative. Here D is its total number of prime factors with multiplicity. -/
theorem separated_or_small {k p q : ℕ} (seq : InSeq k) (hp : p ∈ k.primeFactors)
    (hq : q ∈ k.primeFactors) (lt : p < q)
    (range : ∀ t ∈ k.primeFactors, p ≤ t ∧ t ≤ q) :
    let D := k.primeFactorsList.length
    2*p^D ≤ q^D ∨ p < 2*(D+1)^k.primeFactors.card := by
  let terms : ℕ → Finset ℕ := fun (k : ℕ) => (Finset.Icc 1 k).filter (fun n => rad n = rad k)
  let mass : ℕ → ℕ := fun (k : ℕ) => ∑ n ∈ terms k, n
  let D := k.primeFactorsList.length
  change 2*p^D ≤ q^D ∨ p < 2*(D+1)^k.primeFactors.card
  by_contra! fail
  have P := (Nat.mem_primeFactors.mp hp).1
  have Q := (Nat.mem_primeFactors.mp hq).1
  have posD : 0 < D := List.length_pos_of_mem (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)
  have lower := mass_lower seq.1 hp hq lt range
  change 2*p^D ≤ mass k at lower
  have spread := (degree_interval seq.1.1 range).2
  change k ≤ q^D at spread
  have cut : k < p^(D+1) := by
    rw [pow_succ]; nlinarith [Nat.mul_le_mul_left (p^D) P.two_le]
  have upper := mass_upper P.one_lt posD range cut
  have upper' : mass k < p^(D+1) := calc
    mass k ≤ (D+1)^k.primeFactors.card * k := upper
    _ < (D+1)^k.primeFactors.card * (2*p^D) :=
      Nat.mul_lt_mul_of_pos_left (spread.trans_lt fail.1) (pow_pos (by omega) _)
    _ ≤ p^(D+1) := by
      rw [pow_succ];nlinarith [Nat.mul_le_mul_left (p^D) fail.2]
  have mass_pos : 0 < mass k := lt_of_lt_of_le (Nat.mul_pos (by decide) (pow_pos P.pos _)) lower
  have same : (mass k).primeFactors = k.primeFactors := by
    have sr : rad (mass k) = rad k := seq.2
    simpa only [support_rad] using congrArg Nat.primeFactors sr
  obtain left | right := gap (D:=D) mass_pos P.one_lt Q.pos (fun t ht => range t (same ▸ ht))
  · omega
  · omega

end OMA.AchillesCluster

namespace OMA.AchillesCluster
open OMA.S_oeis_a394555

private theorem difference_bound {p q : ℕ} (le : p ≤ q) (d : ℕ) :
    q^(d+1) ≤ p^(d+1)+(d+1)*(q-p)*q^d := by
  have diff : p+(q-p)=q := by omega
  induction d with
  | zero => simp [le]
  | succ d ih =>
    have left := Nat.mul_le_mul_right p ih
    have right := Nat.mul_le_mul_left ((d+1)*(q-p)*q^d) le
    calc
      q^(d+1+1) = q^(d+1)*p + q^(d+1)*(q-p) := by rw [←Nat.mul_add,diff,pow_succ]
      _ ≤ (p^(d+1)+(d+1)*(q-p)*q^d)*p + q^(d+1)*(q-p) := by omega
      _ ≤ p^(d+1+1)+(d+1+1)*(q-p)*q^(d+1) := by
        rw [pow_succ (a:=p) (n:=d+1),pow_succ (a:=q) (n:=d)]
        nlinarith

/-- In ordinary prime-gap units, large smallest primes force a support interval
wider than a 1/(2D) fraction of its lower endpoint. -/
theorem width_or_small {k p q : ℕ} (seq : InSeq k) (hp : p ∈ k.primeFactors)
    (hq : q ∈ k.primeFactors) (lt : p < q)
    (range : ∀ t ∈ k.primeFactors, p ≤ t ∧ t ≤ q) :
    p < 2*k.primeFactorsList.length*(q-p) ∨ p < 2*(k.primeFactorsList.length+1)^k.primeFactors.card := by
  rcases separated_or_small seq hp hq lt range with spread | small
  · left
    obtain ⟨d,deg⟩ := Nat.exists_eq_succ_of_ne_zero
      (List.length_pos_of_mem (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)).ne'
    rw [deg] at spread ⊢
    by_contra! bad
    have h := difference_bound lt.le d
    have prod := Nat.mul_lt_mul_of_pos_right (bad.trans_lt lt) (pow_pos (Nat.zero_lt_of_lt lt) d)
    rw [pow_succ (a:=q) (n:=d)] at spread h
    change 2*p^(d+1) ≤ q^d*q at spread
    have doubled : 2*((d+1)*(q-p)*q^d) < q^d*q := calc
      _ = 2*(d+1)*(q-p)*q^d := by ring
      _ < q*q^d := prod
      _ = _ := Nat.mul_comm _ _
    omega
  · exact Or.inr small

/-- For support consisting of two twin primes, the smallest prime is strictly
below twice the square of one plus the total prime multiplicity. -/
theorem twin_bound {k p : ℕ} (seq : InSeq k) (supp : k.primeFactors = {p,p+2}) :
    p < 2*(k.primeFactorsList.length+1)^2 := by
  have hp : p ∈ k.primeFactors := by simp [supp]
  have hq : p+2 ∈ k.primeFactors := by simp [supp]
  have range (t : ℕ) (ht : t ∈ k.primeFactors) : p ≤ t ∧ t ≤ p+2 := by
    simp [supp] at ht
    rcases ht with h | h <;> omega
  have count : k.primeFactors.card=2 := by rw [supp];simp
  rcases width_or_small seq hp hq (by omega : p < p+2) range with wide | small
  · simp at wide; nlinarith
  · simpa [count] using small

end OMA.AchillesCluster

namespace OMA.AchillesCluster
open OMA.S_oeis_a394555

/-- Remove one compulsory copy of every prime before enumerating the permitted cofactors. -/
private theorem normalized {k p u x : ℕ} (hp : 1 < p)
    (low : ∀ t ∈ k.primeFactors, p ≤ t) (hu : 0 < u) (bound : u ≤ x) :
    rad (rad k * u) = rad k ↔ u ∣ (rad k)^(Nat.log p x) := by
  have rz := (rad_positive k).ne'
  have supports : rad (rad k*u) = rad k ↔ u.primeFactors ⊆ k.primeFactors := by
    constructor
    · intro same
      have h := support_eq same
      rw [Nat.primeFactors_mul rz hu.ne',support_rad] at h
      exact Finset.union_eq_left.mp h
    · intro incl
      have h := Nat.primeFactors_mul (a:=rad k) (b:=u) rz hu.ne'
      rw [support_rad,Finset.union_eq_left.mpr incl] at h
      exact congrArg (fun s : Finset ℕ => ∏ t ∈ s,t) h
  rw [supports]
  constructor
  · intro incl
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
    intro t j ht hj
    by_cases hz : j=0
    · simp [hz]
    have hpk := incl (Nat.mem_primeFactors.mpr ⟨ht,(dvd_pow_self t hz).trans hj,hu.ne'⟩)
    have tdiv : t ∣ rad k := Finset.dvd_prod_of_mem id hpk
    have lim := Nat.le_log_of_pow_le hp
      ((Nat.pow_le_pow_left (low t hpk) j).trans ((Nat.le_of_dvd hu hj).trans bound))
    exact (pow_dvd_pow_of_dvd tdiv j).trans (pow_dvd_pow _ lim)
  · intro h
    simpa only [support_rad] using (Nat.exists_dvd_pow_iff hu.ne' rz).mp ⟨_,h⟩

/-- The exact same-radical sum is the radical multiplied by a divisor prefix.
Only divisors up to k/r in a single finite divisor set need be considered. -/
theorem mass_eq_cofactor {k p : ℕ} (hp : 1 < p) (low : ∀ t ∈ k.primeFactors, p ≤ t) :
    (fun (k : ℕ) => ∑ n ∈ (fun (k : ℕ) => (Finset.Icc 1 k).filter (fun n => rad n = rad k)) k, n) k = rad k * (fun (k p : ℕ) => let r := rad k; let x := k/r; ∑ u ∈ (r^(Nat.log p x)).divisors.filter (· ≤ x), u) k p := by
  let terms : ℕ → Finset ℕ := fun (k : ℕ) => (Finset.Icc 1 k).filter (fun n => rad n = rad k)
  let mass : ℕ → ℕ := fun (k : ℕ) => ∑ n ∈ terms k, n
  let cofactorSum : ℕ → ℕ → ℕ := fun (k p : ℕ) => let r := rad k; let x := k/r; ∑ u ∈ (r^(Nat.log p x)).divisors.filter (· ≤ x), u
  change mass k = rad k * cofactorSum k p
  let r := rad k
  let x := k/r
  let s := (r^(Nat.log p x)).divisors.filter (· ≤ x)
  have pos : 0 < r := rad_positive k
  have eq : terms k = s.image (fun u => r*u) := by
    ext m
    constructor
    · intro hm
      obtain ⟨mem,same⟩ := Finset.mem_filter.mp hm
      obtain ⟨mpos,mlt⟩ := Finset.mem_Icc.mp mem
      have rd : r ∣ m := by change rad k ∣ m;rw [←same];exact Nat.prod_primeFactors_dvd m
      obtain ⟨u,rfl⟩ := rd
      have upos : 0 < u := Nat.pos_of_mul_pos_left mpos
      have ulimit : u ≤ x := (Nat.le_div_iff_mul_le pos).mpr (by simpa [Nat.mul_comm] using mlt)
      have ud := (normalized hp low upos ulimit).mp same
      exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨ud,pow_ne_zero _ pos.ne'⟩,ulimit⟩,rfl⟩
    · intro hm
      obtain ⟨u,mem,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨dv,ulimit⟩ := Finset.mem_filter.mp mem
      have upos := Nat.pos_of_mem_divisors dv
      have same := (normalized hp low upos ulimit).mpr (Nat.mem_divisors.mp dv).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos pos upos,
        by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le pos).mp ulimit⟩,same⟩
  dsimp only [mass]
  rw [eq, Finset.sum_image]
  · change (∑ u ∈ s, r*u) = r*(∑ u ∈ s,u)
    rw [Finset.mul_sum]
  · intro a _ b _ eq
    exact Nat.eq_of_mul_eq_mul_left pos eq

/-- Smoothness of this smaller cofactor sum is the only radical test needed. -/
theorem witness_test {k p : ℕ} (good : Powerful k) (hp : 1 < p)
    (low : ∀ t ∈ k.primeFactors, p ≤ t) :
    InSeq k ↔ ∃ b : ℕ, (fun (k p : ℕ) => let r := rad k; let x := k/r; ∑ u ∈ (r^(Nat.log p x)).divisors.filter (· ≤ x), u) k p ∣ rad k ^ b := by
  let terms : ℕ → Finset ℕ := fun (k : ℕ) => (Finset.Icc 1 k).filter (fun n => rad n = rad k)
  let mass : ℕ → ℕ := fun (k : ℕ) => ∑ n ∈ terms k, n
  let cofactorSum : ℕ → ℕ → ℕ := fun (k p : ℕ) => let r := rad k; let x := k/r; ∑ u ∈ (r^(Nat.log p x)).divisors.filter (· ≤ x), u
  change InSeq k ↔ ∃ b : ℕ, cofactorSum k p ∣ rad k ^ b
  have eq : mass k = rad k * cofactorSum k p := mass_eq_cofactor hp low
  have positive : 0 < mass k := by
    have mem : k ∈ terms k := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨good.1,le_rfl⟩,rfl⟩
    exact good.1.trans_le (Finset.single_le_sum (f:=fun t : ℕ => t) (fun _ _ => Nat.zero_le _) mem)
  have cs : 0 < cofactorSum k p := Nat.pos_of_mul_pos_left (eq ▸ positive)
  have rz := (rad_positive k).ne'
  rw [Nat.exists_dvd_pow_iff cs.ne' rz,support_rad]
  constructor
  · intro ok
    have h : rad (mass k) = rad k := ok.2
    have ht := support_eq h
    rw [eq,Nat.primeFactors_mul rz cs.ne',support_rad] at ht
    exact Finset.union_eq_left.mp ht
  · intro incl
    refine ⟨good,?_⟩
    change rad (mass k) = rad k
    have same : (mass k).primeFactors = k.primeFactors := by
      rw [eq,Nat.primeFactors_mul rz cs.ne',support_rad,Finset.union_eq_left.mpr incl]
    exact congrArg (fun s : Finset ℕ => ∏ t ∈ s,t) same

end OMA.AchillesCluster

namespace OMA.AchillesCluster
open OMA.S_oeis_a394555

theorem powerful_pow {A e : ℕ} (good : Powerful A) (he : 0 < e) : Powerful (A^e) :=
  ⟨pow_pos good.1 _,fun p P pd =>
    (good.2 p P (P.dvd_of_dvd_pow pd)).trans (dvd_pow_self A he.ne')⟩

private theorem achilles_endpoints {A : ℕ} (good : Achilles A) :
    ∃ p q : ℕ, p ∈ A.primeFactors ∧ q ∈ A.primeFactors ∧ p < q ∧
      ∀ t ∈ A.primeFactors, p ≤ t ∧ t ≤ q := by
  have ha : 1 < A := by
    by_contra! h
    have one : A=1 := by have := good.1.1;omega
    exact good.2 ⟨1,2,by decide,by simp [one]⟩
  let s := A.primeFactors
  have nonempty : s.Nonempty := Nat.nonempty_primeFactors.mpr ha
  let p := s.min' nonempty
  let q := s.max' nonempty
  have pMem : p ∈ s := Finset.min'_mem _ _
  have qMem : q ∈ s := Finset.max'_mem _ _
  have bounds (t : ℕ) (ht : t ∈ s) : p ≤ t ∧ t ≤ q :=
    ⟨Finset.min'_le _ _ ht,Finset.le_max' _ _ ht⟩
  refine ⟨p,q,pMem,qMem,?_,bounds⟩
  by_contra! bad
  have supp : A.primeFactors = {p} := by
    ext t
    simp only [Finset.mem_singleton]
    exact ⟨fun ht => by have := bounds t ht; omega,fun h => h ▸ pMem⟩
  obtain ⟨P,pdvd,az⟩ := Nat.mem_primeFactors.mp pMem
  apply good.2
  refine ⟨p,A.factorization p,(P.pow_dvd_iff_le_factorization az).mp (good.1.2 p P pdvd),?_⟩
  simpa [supp] using Nat.prod_primeFactors_pow_factorization az

end OMA.AchillesCluster

namespace OMA.R_oeis_a394555_R1
open OMA.S_oeis_a394555 OMA.AchillesCluster

/-- Only supports passing the explicit width or size screen need be searched. A witness
is certified by divisibility of a finite divisor-prefix sum by a power of its support. -/
def H1 : Prop := ∃ A e p q b : ℕ, Achilles A ∧ 2 ≤ e ∧
  let k := A^e
  let r := rad k
  let x := k/r
  let d := k.primeFactorsList.length
  p ∈ k.primeFactors ∧ q ∈ k.primeFactors ∧ p < q ∧
  (∀ t ∈ k.primeFactors, p ≤ t ∧ t ≤ q) ∧
  (p < 2*d*(q-p) ∨ p < 2*(d+1)^k.primeFactors.card) ∧
  (∑ u ∈ (r^(Nat.log p x)).divisors.filter (· ≤ x),u) ∣ r^b

/-- Exact reconstruction from the finite divisor prefix, independently of any witness. -/
def H2 : Prop := ∀ k p : ℕ, 1 < p → (∀ t ∈ k.primeFactors,p ≤ t) →
  (∑ m ∈ (Finset.Icc 1 k).filter (fun m => rad m = rad k),m) =
    rad k * (∑ u ∈ (rad k ^ Nat.log p (k/rad k)).divisors.filter (· ≤ k/rad k),u)

theorem normalization : H2 := fun _ _ hp low => mass_eq_cofactor hp low

theorem necessary (h : type_of% @OMA.S_oeis_a394555.main) : H1 := by
  obtain ⟨k,seq,A,e,ach,he,rfl⟩ := h
  obtain ⟨p,q,P,Q,lt,range⟩ := achilles_endpoints ach
  have supp := Nat.primeFactors_pow A (show e ≠ 0 by omega)
  rw [←supp] at P Q range
  have low := fun t ht => (range t ht).1
  obtain ⟨b,test⟩ := (witness_test seq.1 (Nat.mem_primeFactors.mp P).1.one_lt low).mp seq
  exact ⟨A,e,p,q,b,ach,he,P,Q,lt,range,width_or_small seq P Q lt range,test⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394555.main := by
  let terms : ℕ → Finset ℕ := fun (k : ℕ) => (Finset.Icc 1 k).filter (fun n => rad n = rad k)
  let mass : ℕ → ℕ := fun (k : ℕ) => ∑ n ∈ terms k, n
  let cofactorSum : ℕ → ℕ → ℕ := fun (k p : ℕ) => let r := rad k; let x := k/r; ∑ u ∈ (r^(Nat.log p x)).divisors.filter (· ≤ x), u
  rintro ⟨A,e,p,q,b,ach,he,P,_,_,range,_,test⟩ normalize
  let k := A^e
  have good : Powerful k := powerful_pow ach.1 (by omega)
  have low : ∀ t ∈ k.primeFactors,p ≤ t := fun t ht => (range t ht).1
  have eq : mass k = rad k * cofactorSum k p := normalize k p (Nat.mem_primeFactors.mp P).1.one_lt low
  have rz := (rad_positive k).ne'
  have pos : 0 < mass k := by
    have mem : k ∈ terms k := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨good.1,le_rfl⟩,rfl⟩
    exact good.1.trans_le (Finset.single_le_sum (f:=fun t : ℕ => t) (fun _ _ => Nat.zero_le _) mem)
  have cs : 0 < cofactorSum k p := Nat.pos_of_mul_pos_left (eq ▸ pos)
  have sub : (cofactorSum k p).primeFactors ⊆ k.primeFactors := by
    rw [←support_rad k]
    exact (Nat.exists_dvd_pow_iff cs.ne' rz).mp ⟨b,test⟩
  refine ⟨k,⟨good,?_⟩,A,e,ach,he,rfl⟩
  change rad (mass k) = rad k
  have same : (mass k).primeFactors = k.primeFactors := by
    rw [eq,Nat.primeFactors_mul rz cs.ne',support_rad,Finset.union_eq_left.mpr sub]
  exact congrArg (fun s : Finset ℕ => ∏ t ∈ s,t) same

end OMA.R_oeis_a394555_R1

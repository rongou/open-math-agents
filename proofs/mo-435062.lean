import OMAStatements.S_mo_435062

/-!
# Bounding the weighted number of roots of unity modulo almost all integers

For every positive modulus d, the sum in the question is at most
tau(lambda(d)) * phi(d) / lambda(d). On a set of natural density one we
prove d^3 <= lambda(d)^4, and the elementary divisor estimate then
gives the requested exponent 1/2. The density argument below uses only
factorial valuations, counting prime factors and a bound for the divisor
function. The stronger classical normal-order theorem of Erdos, Pomerance
and Schmutz (Acta Arithmetica 58, 1991) provides an alternative route.

Source question by Hhhhhhhhhhh (MathOverflow 435062).
Lean problem statement by @Abomination81. Proof submitted by @jh005479-sudo.
-/

open OMA.S_mo_435062
open ArithmeticFunction

namespace CongruenceBound

theorem kernel_bound (G : Type*) [CommGroup G] [Finite G] (i : ℕ)
    (hi : i ≠ 0) (dv : i ∣ Monoid.exponent G) :
    Nat.card (powMonoidHom (α := G) i).ker * Monoid.exponent G ≤ Nat.card G * i := by
  let f := powMonoidHom (α := G) i
  obtain ⟨g,hg⟩ := Monoid.exists_orderOf_eq_exponent (G := G) Monoid.ExponentExists.of_finite
  have hpow : orderOf (g^i) = Monoid.exponent G / i := by
    rw [orderOf_pow_of_dvd hi (hg ▸ dv), hg]
  have hrange : Monoid.exponent G / i ≤ Nat.card f.range := by
    rw [← hpow]
    exact f.range.orderOf_le_card (Set.toFinite _) ⟨g,rfl⟩
  have product : Nat.card f.ker * Nat.card f.range = Nat.card G := by
    rw [← Subgroup.index_ker, Subgroup.card_mul_index]
  change Nat.card f.ker * _ ≤ _
  calc
    _ = (Nat.card f.ker * (Monoid.exponent G / i)) * i := by
      rw [Nat.mul_assoc, Nat.div_mul_cancel dv]
    _ ≤ (Nat.card f.ker * Nat.card f.range) * i := by gcongr
    _ = _ := by rw [product]

private theorem roots_injective {d i : ℕ} [NeZero d] (hi : i ≠ 0) :
    solutionCount d i ≤ Nat.card (powMonoidHom (α := (ZMod d)ˣ) i).ker := by
  classical
  let s := (Finset.Icc 1 d).filter (fun x => Nat.ModEq d (x^i) 1)
  have hmem (x : s) := Finset.mem_filter.mp x.property
  have hpow (x : s) : (x.val : ZMod d)^i = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ d).2 (hmem x).2
  have hu (x : s) : IsUnit (x.val : ZMod d) :=
    (isUnit_pow_iff hi).1 ((hpow x) ▸ isUnit_one)
  let f (x : s) : (powMonoidHom (α := (ZMod d)ˣ) i).ker :=
    ⟨(hu x).unit, Units.ext (by simpa using hpow x)⟩
  have inj : Function.Injective f := by
    intro x y eq
    have eq' := congrArg (fun z : (powMonoidHom (α := (ZMod d)ˣ) i).ker =>
        ((z.val : (ZMod d)ˣ) : ZMod d)) eq
    have casts : (x.val : ZMod d) = (y.val : ZMod d) := by simpa [f] using eq'
    have modEq := (ZMod.natCast_eq_natCast_iff _ _ _).1 casts
    have hx := Finset.mem_Icc.mp (hmem x).1
    have hy := Finset.mem_Icc.mp (hmem y).1
    apply Subtype.ext
    rcases le_total x.val y.val with h|h
    · have hd := (Nat.modEq_iff_dvd' h).1 modEq
      by_contra! neq
      have := Nat.le_of_dvd (show 0 < y.val-x.val by omega) hd
      omega
    · have hd := (Nat.modEq_iff_dvd' h).1 modEq.symm
      by_contra! neq
      have := Nat.le_of_dvd (show 0 < x.val-y.val by omega) hd
      omega
  simpa [s,solutionCount,Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f inj

theorem root_bound {d i : ℕ} (hd : d ≠ 0) (hi : i ∈ (carmichael d).divisors) :
    solutionCount d i * carmichael d ≤ d.totient * i := by
  let : NeZero d := ⟨hd⟩
  have hpos := Nat.pos_of_mem_divisors hi
  have hdvd := Nat.dvd_of_mem_divisors hi
  have hc := carmichael_eq_exponent hd
  have h := kernel_bound (ZMod d)ˣ i hpos.ne' (hc ▸ hdvd)
  rw [← hc, @Nat.card_eq_fintype_card (ZMod d)ˣ _, ZMod.card_units_eq_totient] at h
  exact (Nat.mul_le_mul_right _ (roots_injective hpos.ne')).trans h

theorem weighted_bound {d : ℕ} (hd : d ≠ 0) :
    weightedCount d * (carmichael d : ℝ) ≤ ((carmichael d).divisors.card : ℝ) * d.totient := by
  classical
  unfold weightedCount
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _i ∈ (carmichael d).divisors, (d.totient : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hpos : (0 : ℝ) < i := by exact_mod_cast Nat.pos_of_mem_divisors hi
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      exact_mod_cast root_bound hd hi
    _ = _ := by simp

end CongruenceBound

namespace CongruenceBound

private theorem local_bound (a k : ℕ) : (a+1)^k ≤ (k.factorial*2^k)*2^a := by
  have start : (a+1)^k ≤ (a+1).ascFactorial k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.ascFactorial_succ, Nat.mul_comm (a+1+k)]
      exact Nat.mul_le_mul ih (by omega)
  calc
    _ ≤ (a+1).ascFactorial k := start
    _ = k.factorial * (a+k).choose k := Nat.ascFactorial_eq_factorial_mul_choose _ _
    _ ≤ k.factorial * 2^(a+k) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = _ := by rw [pow_add]; ring

/-- A uniform divisor bound, using only the binomial theorem at small primes. -/
theorem divisor_power_bound (k : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → n.divisors.card^k ≤ C*n := by
  let c := k.factorial*2^k
  have hc : 0 < c := Nat.mul_pos (Nat.factorial_pos _) (by positivity)
  refine ⟨c^(2^k),pow_pos hc _,?_⟩
  intro n hn
  have loc (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p+1)^k ≤ (if p<2^k then c else 1)*p^(n.factorization p) := by
    let a := n.factorization p
    have p2 := (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h
    · exact (local_bound a k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p2 a))
    · rw [one_mul]
      have a2 : a+1 ≤ 2^a := Nat.lt_two_pow_self
      calc
        _ ≤ (2^a)^k := Nat.pow_le_pow_left a2 k
        _ = (2^k)^a := by rw [← pow_mul, Nat.mul_comm, pow_mul]
        _ ≤ _ := Nat.pow_le_pow_left (by omega) a
  let s := n.primeFactors.filter (fun p => p<2^k)
  have nsmall : s.card ≤ 2^k := by
    have h : s ⊆ Finset.range (2^k) := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card h
  calc
    _ = ∏ p ∈ n.primeFactors, (n.factorization p+1)^k := by
      rw [Nat.card_divisors hn, Finset.prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, (if p<2^k then c else 1)*p^(n.factorization p) :=
      Finset.prod_le_prod' loc
    _ = c^s.card * n := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
        ← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc nsmall)

end CongruenceBound

namespace CongruenceBound

def smallPart (Y n : ℕ) : ℕ :=
  ∏ p ∈ Y.factorial.primeFactors, p ^ n.factorization p

theorem smallPart_pos (Y n : ℕ) : 0 < smallPart Y n :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem factorial_comparison {p Y : ℕ} (hp : p.Prime) (hy : p ≤ Y) (D : ℕ) :
    (D*Y).factorial.factorization p ≤ 4*D*Y.factorial.factorization p := by
  let q := Y / p
  have hq : 1 ≤ q := Nat.div_pos hy hp.pos
  have hpq : p*q ≤ Y := Nat.mul_div_le Y p
  have hlt : Y < p*(q+1) := by
    exact Nat.lt_mul_div_succ Y hp.pos
  have hqY : q ≤ Y.factorial.factorization p := by
    have h := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).2
      (Nat.factorial_dvd_factorial hpq) p
    rw [Nat.factorization_factorial_mul hp] at h
    omega
  have hx := Nat.factorization_factorial_le_div_pred hp (D*Y)
  have hp2 := hp.two_le
  have hp1 : 0 < p-1 := by omega
  have up := (Nat.le_div_iff_mul_le hp1).1 hx
  have hy2 : Y ≤ (p-1)*(4*q) := by
    calc
      Y ≤ p*(q+1) := hlt.le
      _ ≤ p*(2*q) := by gcongr; omega
      _ ≤ (2*(p-1))*(2*q) := by gcongr; omega
      _ = _ := by ring
  have hmul : (D*Y).factorial.factorization p * (p-1) ≤ (4*D*q)*(p-1) := by
    calc
      _ ≤ D*Y := up
      _ ≤ D*((p-1)*(4*q)) := Nat.mul_le_mul_left _ hy2
      _ = _ := by ring
  exact (Nat.le_of_mul_le_mul_right hmul hp1).trans (Nat.mul_le_mul_left _ hqY)

/-- A product moment bound for the part of each integer supported on primes up to Y. -/
theorem mass_bound (Y D : ℕ) :
    (∏ n ∈ Finset.Icc 1 (D*Y), smallPart Y n) ≤ Y ^ (4*(D*Y)) := by
  let s := Finset.Icc 1 (D*Y)
  have fac : (∏ n ∈ s, n) = (D*Y).factorial := by
    rw [← Finset.prod_Ico_id_eq_factorial, Finset.Ico_add_one_right_eq_Icc]
  have hsum (p : ℕ) : (∑ n ∈ s, n.factorization p) = (D*Y).factorial.factorization p := by
    rw [← fac, Nat.factorization_prod_apply]
    exact fun n hn => Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
  calc
    _ = ∏ p ∈ Y.factorial.primeFactors, p ^ (D*Y).factorial.factorization p := by
      change (∏ n ∈ s, ∏ p ∈ _, _) = _
      rw [Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro p _
      rw [Finset.prod_pow_eq_pow_sum, hsum]
    _ ≤ ∏ p ∈ Y.factorial.primeFactors, p ^ (4*D*Y.factorial.factorization p) := by
      apply Finset.prod_le_prod'
      intro p h
      have hp := Nat.prime_of_mem_primeFactors h
      have hy := (hp.dvd_factorial).1 (Nat.dvd_of_mem_primeFactors h)
      exact Nat.pow_le_pow_right hp.pos (factorial_comparison hp hy D)
    _ = Y.factorial ^ (4*D) := by
      conv_rhs => rw [Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero Y), ← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro p _
      rw [← pow_mul, Nat.mul_comm]
    _ ≤ (Y^Y)^(4*D) := Nat.pow_le_pow_left Y.factorial_le_pow _
    _ = _ := by rw [← pow_mul]; congr 1; ring

/-- On a dyadic interval, only a small fraction can have a large small-prime part. -/
theorem small_exceptions (s u D : ℕ) :
    s * ((Finset.Icc 1 (D*2^u)).filter (fun n => 2^s ≤ smallPart (2^u) n)).card
      ≤ u * (4*(D*2^u)) := by
  let domain := Finset.Icc 1 (D*2^u)
  let exc := domain.filter (fun n => 2^s ≤ smallPart (2^u) n)
  have h : (2^s)^exc.card ≤ ∏ n ∈ exc, smallPart (2^u) n := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun n hn => (Finset.mem_filter.mp hn).2)
  have hh : (∏ n ∈ exc, smallPart (2^u) n) ≤ ∏ n ∈ domain, smallPart (2^u) n :=
    Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) (fun n _ _ => smallPart_pos _ n)
  have total := (h.trans hh).trans (mass_bound (2^u) D)
  rw [← pow_mul, ← pow_mul] at total
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).1 total

end CongruenceBound

namespace CongruenceBound
open ArithmeticFunction

theorem lambda_pos {n : ℕ} (hn : n ≠ 0) : 0 < carmichael n := by
  let : NeZero n := ⟨hn⟩
  rw [carmichael_eq_exponent hn]
  exact Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite

private theorem prime_pred_dvd {p n : ℕ} (hp : p.Prime) (h : p ∣ n) : p-1 ∣ carmichael n := by
  have c : carmichael p = p-1 := by
    by_cases two : p=2
    · subst p
      simpa using carmichael_two_pow_of_le_two  (n := 1) (by decide)
    · simpa [Nat.totient_prime hp] using carmichael_pow_of_prime_ne_two 1 hp two
  exact c ▸ carmichael_dvd h

private def products (A : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | k+1 => Finset.image₂ Nat.mul (insert 1 A) (products A k)

private theorem products_card (A : Finset ℕ) (k : ℕ) :
    (products A k).card ≤ (A.card+1)^k := by
  induction k with
  | zero => simp [products]
  | succ k ih =>
    rw [products, pow_succ']
    exact (Finset.card_image₂_le ..).trans (Nat.mul_le_mul (Finset.card_insert_le ..) ih)

private theorem list_in_products {A : Finset ℕ} (k : ℕ) (l : List ℕ)
    (hm : ∀ p ∈ l, p ∈ A) (hl : l.length ≤ k) : l.prod ∈ products A k := by
  induction k generalizing l with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this,products]
  | succ k ih =>
    cases l with
    | nil =>
      exact Finset.mem_image₂.mpr ⟨1,Finset.mem_insert_self ..,1,ih [] (by simp) (by simp),by simp⟩
    | cons a l =>
      simp only [List.length_cons] at hl
      exact Finset.mem_image₂.mpr ⟨a,Finset.mem_insert_of_mem (hm a (by simp)),l.prod,
        ih l (fun p hp => hm _ (List.mem_cons_of_mem _ hp)) (by omega),rfl⟩

private theorem split_list (l : List ℕ) (Y : ℕ) :
    (l.filter (fun p => decide (p ≤ Y))).prod *
      (l.filter (fun p => decide (Y < p))).prod = l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : a ≤ Y <;> simp [ha, Nat.not_lt.mpr, ih, Nat.mul_left_comm,
      Nat.mul_assoc, show (Y < a) ↔ ¬ a ≤ Y by omega] at *

private theorem length_bound (l : List ℕ) (Y : ℕ) (hm : ∀ p ∈ l, Y ≤ p) :
    Y^l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons,List.prod_cons,pow_succ']
    exact Nat.mul_le_mul (hm a (by simp)) (ih (fun p hp => hm _ (List.mem_cons_of_mem _ hp)))

private theorem smooth_list (n Y : ℕ) :
    (n.primeFactorsList.filter (fun p => decide (p ≤ Y))).prod ≤ smallPart Y n := by
  let l := n.primeFactorsList.filter (fun p => decide (p ≤ Y))
  have sub : l.toFinset ⊆ Y.factorial.primeFactors := by
    intro p hp
    have hh := List.mem_filter.mp (List.mem_toFinset.mp hp)
    have hp' := Nat.prime_of_mem_primeFactorsList hh.1
    exact hp'.mem_primeFactors (hp'.dvd_factorial.mpr (of_decide_eq_true hh.2)) (Nat.factorial_ne_zero _)
  change l.prod ≤ _
  rw [Finset.prod_list_count_of_subset l _ sub]
  apply Finset.prod_le_prod'
  intro p hp
  apply Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
  rw [← Nat.primeFactorsList_count_eq]
  exact (List.filter_sublist ..).count_le p

private def candidates (R k v : ℕ) :=
  Finset.image₂ Nat.mul (Finset.Icc 1 R) (products (v.divisors.image (·+1)) k)

private theorem coded {n Y R k : ℕ} (hn : n ≠ 0) (hR : smallPart Y n ≤ R)
    (hl : (n.primeFactorsList.filter (fun p => decide (Y < p))).length ≤ k) :
    n ∈ candidates R k (carmichael n) := by
  let small := n.primeFactorsList.filter (fun p => decide (p ≤ Y))
  let large := n.primeFactorsList.filter (fun p => decide (Y < p))
  have reconstruction : small.prod * large.prod = n := (split_list _ _).trans (Nat.prod_primeFactorsList hn)
  have pos : 0 < small.prod := by
    by_contra! bad
    have : small.prod = 0 := by omega
    simp [this] at reconstruction
    exact hn reconstruction.symm
  refine Finset.mem_image₂.mpr ⟨small.prod, Finset.mem_Icc.mpr ⟨pos,(smooth_list n Y).trans hR⟩,
      large.prod,list_in_products _ _ ?_ hl,reconstruction⟩
  intro p hp
  have hh := (List.mem_filter.mp hp).1
  have pp := Nat.prime_of_mem_primeFactorsList hh
  refine Finset.mem_image.mpr ⟨p-1, Nat.mem_divisors.mpr ⟨prime_pred_dvd pp ?_, (lambda_pos hn).ne'⟩,?_⟩
  · exact (Nat.mem_primeFactorsList_iff_dvd hn pp).mp hh
  · have := pp.two_le; omega

theorem count_coded (k : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ t X Y : ℕ,
    (∀ n, n ∈ Finset.Icc 1 X → (n.primeFactorsList.filter (fun p => decide (Y < p))).length ≤ k) →
    ((Finset.Icc 1 X).filter (fun n => smallPart Y n ≤ 2^(2*t) ∧ carmichael n ≤ 2^(12*t))).card
    ≤ C*2^(15*t) := by
  obtain ⟨c,hc,hdiv⟩ := divisor_power_bound (12*k)
  refine ⟨2^k*c,by positivity,?_⟩
  intro t X Y hlen
  let B := 2^(12*t)
  let R := 2^(2*t)
  have sub : ((Finset.Icc 1 X).filter (fun n => smallPart Y n ≤ R ∧ carmichael n ≤ B))
      ⊆ (Finset.Icc 1 B).biUnion (candidates R k) := by
    intro n hn
    obtain ⟨dom,hs,hl⟩ := Finset.mem_filter.mp hn
    have hn0 := (Finset.mem_Icc.mp dom).1
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_Icc.mpr ⟨lambda_pos (by omega),hl⟩,
      coded (by omega) hs (hlen n dom)⟩
  have bound (v : ℕ) (hv : v ∈ Finset.Icc 1 B) : (candidates R k v).card ≤ R*(2^k*c*2^t) := by
    have h := Finset.mem_Icc.mp hv
    have hv0 : v ≠ 0 := by omega
    have hd := hdiv v hv0
    have hd1 : 1 ≤ v.divisors.card := Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hv0⟩
    have hexp : v.divisors.card^k ≤ c*2^t := by
      apply (Nat.pow_le_pow_iff_left (by decide : 12 ≠ 0)).mp
      calc
        _ = v.divisors.card^(12*k) := by rw [← pow_mul, Nat.mul_comm]
        _ ≤ c*v := hd
        _ ≤ c^12 * B := Nat.mul_le_mul (Nat.le_self_pow (by decide) _) h.2
        _ = _ := by dsimp [B]; rw [mul_pow,← pow_mul, Nat.mul_comm t]
    calc
      _ ≤ (Finset.Icc 1 R).card * (products (v.divisors.image (·+1)) k).card := Finset.card_image₂_le ..
      _ ≤ R*(v.divisors.card+1)^k := by
        simp only [Nat.card_Icc, Nat.add_sub_cancel] 
        exact Nat.mul_le_mul_left _ ((products_card _ _).trans (Nat.pow_le_pow_left (by have := Finset.card_image_le (s := v.divisors) (f := (·+1)); omega) _))
      _ ≤ R*(2*v.divisors.card)^k := by gcongr; omega
      _ ≤ _ := by rw [mul_pow, Nat.mul_assoc (2^k)]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hexp)
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ Finset.Icc 1 B, R*(2^k*c*2^t) := Finset.sum_le_sum bound
    _ = _ := by
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      dsimp [R,B]
      have e : 15*t = 12*t+2*t+t := by omega
      rw [e,pow_add,pow_add]
      ring

theorem long_list {t K n : ℕ} (ht : 2*K ≤ t) (hk : 0 < K) (hn : n ∈ Finset.Icc 1 (2^(16*t))) :
    (n.primeFactorsList.filter (fun p => decide (2^(t/K) < p))).length ≤ 32*K := by
  let Y := 2^(t/K)
  let l := n.primeFactorsList.filter (fun p => decide (Y < p))
  have hn0 := (Finset.mem_Icc.mp hn).1
  have split := (split_list n.primeFactorsList Y).trans (Nat.prod_primeFactorsList (n := n) (by omega))
  have hlprod : l.prod ≤ n := Nat.le_of_dvd (by omega) ⟨_, by simpa [l, Nat.mul_comm] using split.symm⟩
  have hpow := length_bound l Y (fun p hp => (of_decide_eq_true (List.mem_filter.mp hp).2).le)
  have hb : (t/K)*l.length ≤ 16*t := by
    apply (pow_le_pow_iff_right₀ (by decide : (1:ℕ)<2)).1
    rw [pow_mul]
    exact hpow.trans (hlprod.trans (Finset.mem_Icc.mp hn).2)
  have q : 1 ≤ t/K := Nat.div_pos (by omega) hk
  have tbound := Nat.lt_mul_div_succ t hk
  have aux : 16*t ≤ (t/K)*(32*K) := by
    calc
      _ ≤ 16*(K*(t/K+1)) := Nat.mul_le_mul_left _ tbound.le
      _ ≤ 16*(K*(2*(t/K))) := by gcongr; omega
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left (hb.trans aux) q

end CongruenceBound

namespace CongruenceBound
open ArithmeticFunction Filter OMA.S_mo_435062

def exceptional (N : ℕ) := (Finset.Icc 1 N).filter (fun n => (carmichael n)^4 < n^3)

private theorem exceptional_subset {a b : ℕ} (hab : a ≤ b) : exceptional a ⊆ exceptional b := by
  intro n hn
  obtain ⟨h,hp⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h).1, (Finset.mem_Icc.mp h).2.trans hab⟩,hp⟩

/-- For any requested fraction, the exceptional count obeys that fraction on all
sufficiently large powers of 65536. -/
theorem dyadic_exceptions (q : ℕ) (hq : 0 < q) : ∃ T : ℕ, ∀ t ≥ T,
    q * (exceptional (2^(16*t))).card ≤ 2^(16*t) := by
  let K := 4*q
  have hk : 0 < K := Nat.mul_pos (by decide) hq
  obtain ⟨C,_,codes⟩ := count_coded (32*K)
  refine ⟨2*K + 2*q*C,?_⟩
  intro t ht
  let X := 2^(16*t)
  let u := t/K
  let Y := 2^u
  let D := 2^(16*t-u)
  have ut : u ≤ 16*t := by have := Nat.div_le_self t K; dsimp [u]; omega
  have decomp : D*2^u = X := by
    dsimp [D,X]; rw [← pow_add, Nat.sub_add_cancel ut]
  let A := (Finset.Icc 1 X).filter (fun n => 2^(2*t) ≤ smallPart Y n)
  let B := (Finset.Icc 1 X).filter (fun n => smallPart Y n ≤ 2^(2*t) ∧ carmichael n ≤ 2^(12*t))
  have boundA : (2*q)*A.card ≤ X := by
    have sm := small_exceptions (2*t) u D
    rw [decomp] at sm
    change 2*t*A.card ≤ u*(4*X) at sm
    have qmul := Nat.div_mul_le_self t K
    have cb : K*u ≤ t := by simpa [u,Nat.mul_comm] using qmul
    have chain : (2*t)*((2*q)*A.card) ≤ (2*t)*X := by
      calc
        _ = (2*q)*(2*t*A.card) := by ring
        _ ≤ (2*q)*(u*(4*X)) := Nat.mul_le_mul_left _ sm
        _ = 2*(K*u)*X := by dsimp [K]; ring
        _ ≤ 2*t*X := by gcongr
    exact Nat.le_of_mul_le_mul_left chain (by omega)
  have boundB : (2*q)*B.card ≤ X := by
    have cod := codes t X Y (fun n h => long_list (by omega) hk h)
    have eqpow : 2^(15*t) * 2^t = X := by dsimp [X]; rw [← pow_add]; congr 1; omega
    have tc : 2*q*C ≤ 2^t := (show 2*q*C ≤ t by omega).trans (Nat.lt_two_pow_self.le)
    calc
      _ ≤ (2*q)*(C*2^(15*t)) := Nat.mul_le_mul_left _ cod
      _ = 2^(15*t)*(2*q*C) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ tc).trans_eq eqpow
  have sub : exceptional X ⊆ A ∪ B := by
    intro n hn
    obtain ⟨dom,bad⟩ := Finset.mem_filter.mp hn
    by_cases small : 2^(2*t) ≤ smallPart Y n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨dom,small⟩)
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨dom, by omega, ?_⟩)
    by_contra! high
    have nn := (Finset.mem_Icc.mp dom).2
    have poweq : X^3 = (2^(12*t))^4 := by
      dsimp [X]; rw [← pow_mul,← pow_mul]; congr 1; ring
    exact (not_lt_of_ge ((Nat.pow_le_pow_left nn 3).trans (poweq ▸ (Nat.pow_le_pow_left high.le 4)))) bad
  have e := (Finset.card_le_card sub).trans (Finset.card_union_le A B)
  change q*(exceptional X).card ≤ X
  calc
    _ ≤ q*(A.card+B.card) := Nat.mul_le_mul_left _ e
    _ ≤ X := by rw [Nat.mul_add]; nlinarith only [boundA,boundB]

/-- The same bound holds for every sufficiently large cut-off. -/
theorem sparse (q : ℕ) (hq : 0 < q) : ∃ M : ℕ, ∀ N ≥ M,
    q*(exceptional N).card ≤ N := by
  obtain ⟨T,hT⟩ := dyadic_exceptions (65536*q) (by positivity)
  refine ⟨65536^T,?_⟩
  intro N hN
  have Npos : 0 < N := (pow_pos (by decide : 0 < (65536:ℕ)) T).trans_le hN
  let t := Nat.log 65536 N
  have Tle : T ≤ t := (Nat.le_log_iff_pow_le (by decide) Npos.ne').2 hN
  have near : N ≤ 2^(16*(t+1)) := by
    have h := (Nat.lt_pow_succ_log_self (by decide : 1 < 65536) N).le
    simpa [t, pow_mul] using h
  have top : 2^(16*(t+1)) ≤ 65536*N := by
    have h := Nat.pow_log_le_self 65536 Npos.ne'
    change 2^(16*(t+1)) ≤ _
    rw [pow_mul, pow_succ']
    exact Nat.mul_le_mul_left _ h
  have hh := (Nat.mul_le_mul_left (65536*q) (Finset.card_le_card (exceptional_subset near))).trans
    ((hT (t+1) (by omega)).trans top)
  rw [Nat.mul_assoc] at hh
  exact Nat.le_of_mul_le_mul_left hh (by decide)

end CongruenceBound

namespace CongruenceBound
open ArithmeticFunction Filter OMA.S_mo_435062

theorem pointwise : ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → n^3 ≤ (carmichael n)^4 →
    weightedCount n ≤ (C : ℝ) * Real.sqrt (carmichael n) := by
  obtain ⟨C,hC,divs⟩ := divisor_power_bound 6
  refine ⟨C,hC,?_⟩
  intro n hn size
  let l : ℝ := carmichael n
  let w := weightedCount n
  let τ : ℝ := (carmichael n).divisors.card
  have lp : 0 < l := by dsimp [l]; exact_mod_cast lambda_pos hn
  have wp : 0 ≤ w := by dsimp [w,weightedCount]; positivity
  have ker : w*l ≤ τ*n := (weighted_bound hn).trans (by
    dsimp [τ]; gcongr; exact_mod_cast Nat.totient_le n)
  have divisor : τ^6 ≤ (C:ℝ)*l := by dsimp [τ,l]; exact_mod_cast divs _ (lambda_pos hn).ne'
  have si : (n:ℝ)^3 ≤ l^4 := by dsimp [l]; exact_mod_cast size
  have one : (1:ℝ) ≤ C := by exact_mod_cast hC
  have cp : (C:ℝ) ≤ (C:ℝ)^6 := by nlinarith only [pow_le_pow_right₀ one (by decide : 1 ≤ 6), pow_one (C:ℝ)]
  have factor : (w*l)^6 ≤ (((C:ℝ)*Real.sqrt l)*l)^6 := by
    calc
      _ ≤ (τ*(n:ℝ))^6 := pow_le_pow_left₀ (mul_nonneg wp lp.le) ker _
      _ = τ^6*((n:ℝ)^3)^2 := by ring
      _ ≤ ((C:ℝ)*l)*(l^4)^2 := by gcongr
      _ ≤ ((C:ℝ)^6*l)*(l^4)^2 := by gcongr
      _ = _ := by
        have hs := Real.sq_sqrt lp.le
        calc
          _ = (C:ℝ)^6 * l^3 * l^6 := by ring
          _ = (C:ℝ)^6 * ((Real.sqrt l)^2)^3 * l^6 := by rw [hs]
          _ = _ := by ring
  have hprod := (pow_le_pow_iff_left₀ (mul_nonneg wp lp.le)
      (mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) lp.le) (by decide : 6 ≠ 0)).mp factor
  exact (mul_le_mul_iff_left₀ lp).mp hprod

theorem density_one {P : ℕ → Prop} (good : ∀ n : ℕ, n ≠ 0 → n^3 ≤ (carmichael n)^4 → P n) :
    Tendsto (proportion P) atTop (nhds 1) := by
  classical
  refine Metric.tendsto_atTop.mpr ?_
  intro ε he
  obtain ⟨q,hq⟩ := exists_nat_one_div_lt he
  obtain ⟨M,hM⟩ := sparse (q+1) (by omega)
  refine ⟨M+1,?_⟩
  intro N hN
  have hn : 0 < N := by omega
  have RN : (0:ℝ) < N := by exact_mod_cast hn
  let S := Finset.Icc 1 N
  let A := (S.filter P).card
  let B := (S.filter (fun n => ¬ P n)).card
  have ab : A+B=N := by
    dsimp [A,B,S]
    rw [Finset.card_filter_add_card_filter_not, Nat.card_Icc, Nat.add_sub_cancel]
  have sub : S.filter (fun n => ¬ P n) ⊆ exceptional N := by
    intro n h
    obtain ⟨dom,bad⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨dom,?_⟩
    by_contra! hyp
    exact bad (good n (by have := (Finset.mem_Icc.mp dom).1; omega) hyp)
  have bnd : (q+1)*B ≤ N := (Nat.mul_le_mul_left _ (Finset.card_le_card sub)).trans (hM N (by omega))
  have realb : ((q:ℝ)+1)*B ≤ N := by exact_mod_cast bnd
  have realab : (A:ℝ)+B=N := by exact_mod_cast ab
  have qp : (0:ℝ) < (q:ℝ)+1 := by positivity
  have frac : (B:ℝ)/N ≤ 1/((q:ℝ)+1) := (div_le_div_iff₀ RN qp).2 (by linarith)
  have err : (A:ℝ)/N - 1 = -((B:ℝ)/N) := by field_simp; linarith
  rw [Real.dist_eq]
  change |(A:ℝ)/N-1| < ε
  rw [err,abs_neg,abs_of_nonneg (by positivity)]
  exact frac.trans_lt hq

end CongruenceBound

theorem OMA.solution : type_of% @OMA.S_mo_435062.main := by
  obtain ⟨C,hC,h⟩ := CongruenceBound.pointwise
  refine ⟨1/2,by norm_num,by norm_num,(C:ℝ),by exact_mod_cast hC, CongruenceBound.density_one ?_⟩
  intro n hn hn'
  simpa only [Real.sqrt_eq_rpow] using h n hn hn'

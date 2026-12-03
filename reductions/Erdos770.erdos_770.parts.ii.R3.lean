import FormalConjectures.ErdosProblems.«770»
import Mathlib

/-!
Test the divergence in Erdős problem 770 on prime exponents and powers of each fixed
prime separately. A grid of 2- and 3-smooth integers bounds each prime witness in
the first test by 6 to the power floor(sqrt(p)). For a finite set of bases, the powers in the second test may vary
from base to base. A single exponent suffices after taking their maximum.
The divisibility observation for the special case h(n)=3 also appears in the
Erdős Problems discussion of problem 770.
-/

-- Credit: @SaveEnergy
namespace OMA.R_Erdos770_erdos_770_parts_ii_R3

open Filter

/-- At every cutoff, a common prime obstruction exists for all sufficiently large prime exponents. -/
def H1 : Prop :=
  ∀ M : ℕ, 3 ≤ M → ∃ P : ℕ, ∀ p ≥ P, p.Prime →
    ∃ q : ℕ, q.Prime ∧ q ≤ 6^(Nat.sqrt p) ∧ ∀ l : ℕ, l.Prime → l ≤ M → 1 ≡ l^p [MOD q]

/-- At each fixed prime exponent base p, all primes up to the cutoff have p-power
order modulo the same prime q. -/
def H2 : Prop :=
  ∀ M : ℕ, 3 ≤ M → ∀ p : ℕ, p.Prime →
    ∃ q : ℕ, q.Prime ∧ ∀ l : ℕ, l.Prime → l ≤ M → ∃ k : ℕ, 1 ≡ l^(p^k) [MOD q]

theorem h_mono_dvd {a b : ℕ} (dv : a ∣ b) : Erdos770.h a ≤ Erdos770.h b := by
  unfold Erdos770.h
  apply sInf_le_sInf
  rintro m ⟨hm,hg⟩
  let I := Finset.Icc 2 m.toNat
  have div : ((I.image fun i => i^a-1).gcd id) ∣ ((I.image fun i => i^b-1).gcd id) := by
    apply Finset.dvd_gcd
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have d : (I.image fun j => j^a-1).gcd id ∣ i^a-1 :=
      Finset.gcd_dvd (f := id) (Finset.mem_image_of_mem (fun j => j^a-1) hi)
    exact d.trans (Nat.pow_sub_one_dvd_pow_sub_one i dv)
  change (I.image fun i => i^b-1).gcd id = 1 at hg
  rw [hg] at div
  exact ⟨hm,Nat.dvd_one.mp div⟩

-- If all large primes and one power of each small prime are good, only bounded
-- integers can be bad for any property inherited by multiples.
theorem eventually_of_prime_tests {good : ℕ → Prop}
    (up : ∀ {a b : ℕ}, a ∣ b → good a → good b)
    {P : ℕ} (large : ∀ p ≥ P, p.Prime → good p)
    (powers : ∀ p : ℕ, p.Prime → ∃ k : ℕ, good (p^k)) :
    ∀ᶠ n : ℕ in atTop, good n := by
  classical
  let k (p : ℕ) := if hp : p.Prime then Classical.choose (powers p hp) else 0
  have hk (p : ℕ) (hp : p.Prime) : good (p^(k p)) := by
    simpa [k,hp] using Classical.choose_spec (powers p hp)
  let primes := P.primesLE
  let cap := ∏ p ∈ primes, p^(k p)
  filter_upwards [eventually_ge_atTop (cap+1)] with n hn
  by_contra bad
  have nonzero : n ≠ 0 := by omega
  have subset : n.primeFactors ⊆ primes := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    apply Nat.mem_primesLE.mpr
    refine ⟨?_,pp⟩
    by_contra! h
    exact bad (up (Nat.dvd_of_mem_primeFactors hp) (large p h.le pp))
  have small (p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p < k p := by
    have pp := Nat.prime_of_mem_primeFactors hp
    by_contra! h
    exact bad (up ((pp.pow_dvd_iff_le_factorization nonzero).mpr h) (hk p pp))
  have bound : n ≤ cap := calc
    n = ∏ p ∈ n.primeFactors, p^(n.factorization p) := Nat.prod_primeFactors_pow_factorization nonzero
    _ ≤ ∏ p ∈ n.primeFactors, p^(k p) := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun p hp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (small p hp).le)
    _ ≤ cap := Finset.prod_le_prod_of_subset_of_one_le' subset (fun p hp _ =>
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primesLE hp).pos)
  omega

private theorem allBases {M n q : ℕ}
    (primes : ∀ l : ℕ, l.Prime → l ≤ M → 1 ≡ l^n [MOD q]) :
    ∀ i : ℕ, 0 < i → i ≤ M → 1 ≡ i^n [MOD q] := by
  apply induction_on_primes
  · intro h
    omega
  · intro _ _
    rw [one_pow]
  · intro l a hl ih pos cap
    have ha : 0 < a := Nat.pos_of_mul_pos_left pos
    have dl : l ∣ l*a := dvd_mul_right ..
    have da : a ∣ l*a := dvd_mul_left ..
    have modL := primes l hl ((Nat.le_of_dvd pos dl).trans cap)
    have modA := ih ha ((Nat.le_of_dvd pos da).trans cap)
    simpa [mul_pow] using modL.mul modA

private theorem cut_le_h {M n q : ℕ} (hq : q.Prime)
    (primes : ∀ l : ℕ, l.Prime → l ≤ M → 1 ≡ l^n [MOD q]) :
    (M : ℕ∞) ≤ Erdos770.h n := by
  apply le_sInf
  rintro m ⟨_,hg⟩
  by_contra! below
  obtain ⟨j,rfl⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt below)
  have cut : j ≤ M := by exact_mod_cast below.le
  have dv : q ∣ ((Finset.Icc 2 (j : ℕ∞).toNat).image fun i => i^n-1).gcd id := by
    apply Finset.dvd_gcd
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨lo,upper⟩ := Finset.mem_Icc.mp hi
    have im : i ≤ M := (by simpa using upper : i ≤ j).trans cut
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp
      (allBases primes i (by omega) im)
  rw [hg] at dv
  exact hq.one_lt.ne' (Nat.dvd_one.mp dv)

private theorem power_test {M p q : ℕ} (hq : q.Prime)
    (oneBase : ∀ l : ℕ, l.Prime → l ≤ M → ∃ k : ℕ, 1 ≡ l^(p^k) [MOD q]) :
    ∃ K : ℕ, (M : ℕ∞) ≤ Erdos770.h (p^K) := by
  classical
  let k (l : ℕ) := if h : l ∈ M.primesLE then Classical.choose
    (oneBase l (Nat.prime_of_mem_primesLE h) (Nat.le_of_mem_primesLE h)) else 0
  have hk (l : ℕ) (h : l ∈ M.primesLE) : 1 ≡ l^(p^(k l)) [MOD q] := by
    simpa [k,h] using Classical.choose_spec
      (oneBase l (Nat.prime_of_mem_primesLE h) (Nat.le_of_mem_primesLE h))
  let K := M.primesLE.sup k
  refine ⟨K, cut_le_h hq ?_⟩
  intro l hl lo
  have mem := Nat.mem_primesLE.mpr ⟨lo,hl⟩
  have expDv : p^(k l) ∣ p^K := pow_dvd_pow p (Finset.le_sup mem)
  obtain ⟨j,hj⟩ := expDv
  simpa only [hj,pow_mul,one_pow] using (hk l mem).pow j

-- A rectangular grid of 2- and 3-smooth integers gives an upper bound on a
-- simultaneous prime divisor. This applies to every positive exponent n.
theorem grid_bound {n q a b : ℕ} (hn : 0 < n) (hq : q.Prime)
    (h2 : 1 ≡ 2^n [MOD q]) (h3 : 1 ≡ 3^n [MOD q])
    (wide : n < (a+1)*(b+1)) : q ≤ 2^a*3^b := by
  classical
  by_contra! beyond
  let : Fact q.Prime := ⟨hq⟩
  let val (i : Fin (a+1) × Fin (b+1)) : ℕ := 2^i.1.val * 3^i.2.val
  have below (i) : val i < q := by
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_of_lt_succ i.1.isLt)) (Nat.pow_le_pow_right (by decide : 0 < 3)
      (Nat.le_of_lt_succ i.2.isLt))) beyond
  have f2 (x y : ℕ) : (2^x*3^y).factorization 2 = x := by
    simp [Nat.factorization_mul (by positivity : 2^x ≠ 0) (by positivity : 3^y ≠ 0),
      Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization]
  have f3 (x y : ℕ) : (2^x*3^y).factorization 3 = y := by
    simp [Nat.factorization_mul (by positivity : 2^x ≠ 0) (by positivity : 3^y ≠ 0),
      Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization]
  have inject : Function.Injective (fun i => (val i : ZMod q)) := by
    intro i j eq
    have same := congrArg ZMod.val eq
    rw [ZMod.val_natCast_of_lt (below i), ZMod.val_natCast_of_lt (below j)] at same
    have fac (p : ℕ) := congrArg (fun x : ℕ => x.factorization p) same
    exact Prod.ext (Fin.ext (by simpa only [val,f2] using fac 2))
      (Fin.ext (by simpa only [val,f3] using fac 3))
  have two : (2 : ZMod q)^n = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff 1 (2^n) q).mpr h2 |>.symm
  have three : (3 : ZMod q)^n = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff 1 (3^n) q).mpr h3 |>.symm
  let roots := Polynomial.nthRootsFinset n (1 : ZMod q)
  have hits (i : Fin (a+1) × Fin (b+1)) : (val i : ZMod q) ∈ roots := by
    apply (Polynomial.mem_nthRootsFinset hn _).mpr
    simp only [val,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm i.1.val n, Nat.mul_comm i.2.val n, pow_mul,
      pow_mul, two, three, one_pow, one_pow, one_mul]
  have rootCard : roots.card ≤ n := by
    dsimp only [roots]
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n _)
  have incl : (Finset.univ.image fun i => (val i : ZMod q)) ⊆ roots := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact hits i
  have atMost := (Finset.card_le_card incl).trans rootCard
  rw [Finset.card_image_of_injective _ inject] at atMost
  simp at atMost
  omega

theorem sqrt_bound {n q : ℕ} (hn : 0 < n) (hq : q.Prime)
    (h2 : 1 ≡ 2^n [MOD q]) (h3 : 1 ≡ 3^n [MOD q]) : q ≤ 6^(Nat.sqrt n) := by
  rw [show (6 : ℕ) = 2*3 by decide, mul_pow]
  exact grid_bound hn hq h2 h3 (Nat.lt_succ_sqrt n)

-- The tests are also necessary. A large value of h prevents the gcd at the cutoff
-- from being one, so one of its prime factors works simultaneously for every base.
theorem necessary_tests (limit : Filter.liminf Erdos770.h Filter.atTop = ⊤) : H1 ∧ H2 := by
  have large (M : ℕ) : ∀ᶠ n : ℕ in atTop, (M : ℕ∞) < Erdos770.h n :=
    eventually_lt_of_lt_liminf (by rw [limit]; exact ENat.natCast_lt_top M)
  have witness {M n : ℕ} (hm : 3 ≤ M) (hn : (M : ℕ∞) < Erdos770.h n) :
      ∃ q : ℕ, q.Prime ∧ ∀ l : ℕ, l.Prime → l ≤ M → 1 ≡ l^n [MOD q] := by
    let vals := (Finset.Icc 2 M).image (fun i : ℕ => i^n-1)
    have notOne : vals.gcd id ≠ 1 := by
      intro one
      apply hn.not_ge
      apply sInf_le
      refine ⟨?_, ?_⟩
      · exact_mod_cast (show 2 < M by omega)
      · simpa [vals] using one
    obtain ⟨q,hq,dv⟩ := Nat.exists_prime_and_dvd notOne
    refine ⟨q,hq,?_⟩
    intro l hl lo
    have mem : l ∈ Finset.Icc 2 M := Finset.mem_Icc.mpr ⟨hl.two_le,lo⟩
    have gcdDvd : vals.gcd id ∣ l^n-1 := Finset.gcd_dvd (f := id)
      (Finset.mem_image_of_mem (fun i : ℕ => i^n-1) mem)
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hl.pos)).mpr (dv.trans gcdDvd)
  constructor
  · intro M hm
    obtain ⟨P,hP⟩ := Filter.eventually_atTop.mp (large M)
    refine ⟨P, ?_⟩
    intro p hp pp
    obtain ⟨q,hq,obs⟩ := witness hm (hP p hp)
    exact ⟨q,hq,sqrt_bound pp.pos hq (obs 2 Nat.prime_two (by omega)) (obs 3 Nat.prime_three hm),obs⟩
  · intro M hm p hp
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (large M)
    obtain ⟨q,hq,all⟩ := witness hm (hN (p^N) (N.lt_pow_self hp.one_lt).le)
    exact ⟨q,hq,fun l hl lo => ⟨N,all l hl lo⟩⟩

theorem main : H1 → H2 → type_of% @Erdos770.erdos_770.parts.ii := by
  intro hp hpow
  rw [ENat.eq_top_iff_forall_ge]
  intro m
  let M := max 3 m
  obtain ⟨P,primes⟩ := hp M (le_max_left _ _)
  have ev : ∀ᶠ n : ℕ in atTop, (M : ℕ∞) ≤ Erdos770.h n := by
    apply eventually_of_prime_tests (P := P)
    · exact fun dv h => h.trans (h_mono_dvd dv)
    · intro p large pp
      obtain ⟨q,hq,_,obs⟩ := primes p large pp
      exact cut_le_h hq obs
    · intro p pp
      obtain ⟨q,hq,obs⟩ := hpow M (le_max_left _ _) p pp
      exact power_test hq obs
  apply le_liminf_of_le (by isBoundedDefault)
  exact ev.mono fun _ h => (show (m : ℕ∞) ≤ M by exact_mod_cast le_max_right 3 m).trans h

end OMA.R_Erdos770_erdos_770_parts_ii_R3

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2
import Mathlib.Tactic
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LucasPrimality

/-! Exact gap certificates at the three residual prime squares. The path-weight
argument and normalization use @ubuwaits's PrimeSquare.lean at revision
7f823682d6ffe00120e993b4d8da86dfc66c136d. All interval and compositeness
tests run inside the kernel. The final finite rows prove that even the
remaining binary exponents 5 through 48 are impossible. -/
namespace BalanceFactors
theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

-- Every odd prime c outside N has exactly one source on the left of (E).
theorem facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h

theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

end BalanceFactors
namespace SmallSquare
open BalanceFactors

structure Balance (z e a : ℕ) (S : Finset ℕ) : Prop where
  prime : z.Prime
  simple : ∀ p∈S,p.Prime ∧ p≠2
  outside : ∀ p∈S,¬p∣2^a*z^e
  eqn : (2^a+1)*(z^e+1)*∏ p∈S,(p+1)=2^(a+1)*z^e*∏ p∈S,p

def primal (n : ℕ) : Bool :=
  decide (2≤n) && (List.range (n.sqrt+1)).all (fun m => decide (m<2 ∨ ¬m∣n))

theorem primal_sound {n : ℕ} (ok : primal n=true) : n.Prime := by
  obtain ⟨lim,checks⟩ := Bool.and_eq_true_iff.mp ok
  refine Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true lim,?_⟩
  intro m lo hi
  have chk := List.all_eq_true.mp checks m (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact (of_decide_eq_true chk).resolve_left (by omega)

def trace (z c b : ℕ) : List ℕ → Bool
  | [] => true
  | p::ps => trace z c b ps &&
      (primal p && decide (p≠2 ∧ p≠z ∧ (p∣c ∨ p∣b ∨ ∃ t∈ps,p∣t+1)))

def collision (z c b q : ℕ) (ps : List ℕ) : Bool :=
  trace z c b ps && (primal q && decide (q≠2 ∧ q≠z ∧
    q*q∣b*c*∏ t∈ps.toFinset,(t+1)))

variable {z e a c b : ℕ} {S : Finset ℕ} (h : Balance z e a S)
include h

theorem support : ∀ p : ℕ,p.Prime → p∣z^e → p∈({z}:Finset ℕ) := fun p hp dv =>
  Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp h.prime).mp (hp.dvd_of_dvd_pow dv))

theorem trace_sound (cs : c∣z^e+1) (bs : b∣2^a+1) {ps : List ℕ} (ht : trace z c b ps=true) :
    ∀ p∈ps,p∈S := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨ok,last⟩ := Bool.and_eq_true_iff.mp ht
    obtain ⟨prime,other⟩ := Bool.and_eq_true_iff.mp last
    have pp := primal_sound prime
    obtain ⟨p2,pz,source⟩ := of_decide_eq_true other
    have closed := ih ok
    have step : p∈S := by
      obtain ⟨child,binary,_,_,_,_,core,_⟩ := facts h.simple (support h) h.eqn
      rcases source with root|root|⟨t,tm,dv⟩
      · exact core p pp p2 (by simpa using pz) (root.trans cs)
      · exact binary p pp p2 (by simpa using pz) (root.trans bs)
      · exact child p pp p2 (by simpa using pz) t (closed t tm) dv
    intro t mem
    rcases List.mem_cons.mp mem with rfl|tm
    · exact step
    · exact closed t tm

theorem collision_false (cs : c∣z^e+1) (bs : b∣2^a+1) {q : ℕ} {ps : List ℕ}
    (proof : collision z c b q ps=true) : False := by
  obtain ⟨tr,last⟩ := Bool.and_eq_true_iff.mp proof
  obtain ⟨prime,other⟩ := Bool.and_eq_true_iff.mp last
  have qp := primal_sound prime
  obtain ⟨q2,qz,div⟩ := of_decide_eq_true other
  have sub : ps.toFinset⊆S := fun t tm => trace_sound h cs bs tr t (List.mem_toFinset.mp tm)
  have fac := Finset.prod_dvd_prod_of_subset _ _ (fun t : ℕ => t+1) sub
  exact S_sq h.simple (support h) h.eqn qp q2 (by simpa using qz)
    (div.trans (mul_dvd_mul (mul_dvd_mul bs cs) fac))

end SmallSquare
namespace Erdos1052.CoreBounds

abbrev sigmaU (b : ℕ) := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)

def Admits (c a : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime) ∧
    sigmaU (2 ^ a * c) * (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * ∏ q ∈ S, q

abbrev core (n : ℕ) :=
  ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p

theorem admits_of_perfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    Admits (core n) (n.factorization 2) := by
  obtain ⟨_, _, S, _, hS, hbal, _, _⟩ := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  exact ⟨S, fun q hq => (hS q hq).1, hbal⟩

theorem squarefree_product_valuation (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (p : ℕ) :
    (∏ q ∈ S, q).factorization p = if p ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod (fun q hq => (hS q hq).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun q hq => by rw [(hS q hq).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S p _

theorem square_obstruction {p v : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (hv : v ≠ 0) (hpv : ¬ p ∣ v) (hS : ∀ q ∈ S, q.Prime) :
    ¬ p ^ 2 ∣ v * ∏ q ∈ S, q := by
  have hprod := Finset.prod_ne_zero_iff.mpr (fun q hq => (hS q hq).ne_zero)
  intro hd
  have h := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) (mul_ne_zero hv hprod)).2 hd p
  rw [hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_mul hv hprod,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpv, zero_add,
    squarefree_product_valuation S hS] at h
  split at h <;> omega

theorem forced_member {p u v : ℕ} {S : Finset ℕ} (hp : p.Prime) (hpv : ¬ p ∣ v)
    (hS : ∀ q ∈ S, q.Prime) (hbal : u * (∏ q ∈ S, (1 + q)) = v * ∏ q ∈ S, q)
    (hd : p ∣ u * ∏ q ∈ S, (1 + q)) : p ∈ S := by
  rw [hbal] at hd
  obtain ⟨q, hq, hdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp
    ((hp.dvd_mul.mp hd).resolve_left hpv)
  simpa only [((hS q hq).dvd_iff_eq hp.ne_one).mp hdiv] using hq

theorem sigma_factor {b p : ℕ} (hp : p ∈ b.primeFactors) :
    1 + p ^ b.factorization p ∣ sigmaU b :=
  Finset.dvd_prod_of_mem (fun q => 1 + q ^ b.factorization q) hp

-- A multiplicative weight bounds the entire contribution of primes above x.
-- For an odd prime q in the completion, d q is the odd part of q+1.
def weight (x p : ℕ) : ℚ :=
  if p ≤ x then 1 + 2 / (x : ℚ) else (p : ℚ) / (p - 1 : ℚ)

def weightProd (x n : ℕ) : ℚ := (n.primeFactorsList.map (weight x)).prod

theorem weight_bounds {x : ℕ} (hx : 1 ≤ x) (p : ℕ) :
    1 ≤ weight x p ∧ weight x p ≤ 1 + 2 / (x : ℚ) := by
  have hx' : (0 : ℚ) < x := by exact_mod_cast (show 0 < x by omega)
  by_cases hp : p ≤ x
  · rw [weight, if_pos hp]
    constructor <;> linarith [show 0 ≤ 2 / (x : ℚ) by positivity]
  · rw [weight, if_neg hp]
    have hpx : (x : ℚ) + 1 ≤ p := by exact_mod_cast (show x + 1 ≤ p by omega)
    have hden : (0 : ℚ) < p - 1 := by linarith
    constructor
    · apply (le_div_iff₀ hden).2
      linarith
    · rw [div_le_iff₀ hden]
      field_simp
      nlinarith

theorem weightProd_bounds {x : ℕ} (hx : 1 ≤ x) (n : ℕ) :
    1 ≤ weightProd x n ∧ weightProd x n ≤ (1 + 2 / (x : ℚ)) ^ n.primeFactorsList.length := by
  unfold weightProd
  induction n.primeFactorsList with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    obtain ⟨h1, h2⟩ := weight_bounds hx p
    constructor
    · simpa using mul_le_mul h1 ih.1 (by norm_num : (0 : ℚ) ≤ 1) (by linarith)
    · rw [mul_comm (weight x p)]
      exact mul_le_mul ih.2 h2 (by linarith) (by positivity)

theorem weightProd_prime (x : ℕ) {p : ℕ} (hp : p.Prime) : weightProd x p = weight x p := by
  simp [weightProd, Nat.primeFactorsList_prime hp]

theorem weightProd_mul (x : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    weightProd x (a*b) = weightProd x a * weightProd x b := by
  simpa [weightProd] using ((Nat.perm_primeFactorsList_mul ha hb).map (weight x)).prod_eq

theorem weightProd_dvd {x a b : ℕ} (hx : 1 ≤ x) (hb : b ≠ 0) (hd : a ∣ b) :
    weightProd x a ≤ weightProd x b := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨ha, hk⟩ := mul_ne_zero_iff.mp hb
  rw [weightProd_mul x ha hk]
  have h1 := (weightProd_bounds hx a).1
  have h2 := (weightProd_bounds hx k).1
  simpa using mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ weightProd x a)

theorem weightProd_finset (x : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ q ∈ S, f q ≠ 0) :
    weightProd x (∏ q ∈ S, f q) = ∏ q ∈ S, weightProd x (f q) := by
  induction S using Finset.induction_on with
  | empty => simp [weightProd]
  | @insert p S hp ih =>
    have hS (q : ℕ) (hq : q ∈ S) := hf q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      weightProd_mul x (hf _ (Finset.mem_insert_self p S)) (Finset.prod_ne_zero_iff.mpr hS),
      ih hS]

def pathBound (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

abbrev oddPart (n : ℕ) := ordCompl[2] n

theorem oddPart_prod (S : Finset ℕ) (f : ℕ → ℕ) :
    oddPart (∏ q ∈ S, f q) = ∏ q ∈ S, oddPart (f q) := by
  induction S using Finset.induction_on with
  | empty => simp [oddPart]
  | @insert q S hq ih =>
    rw [Finset.prod_insert hq, Finset.prod_insert hq, ← ih]
    exact Nat.ordCompl_mul _ _ 2

theorem compatible_from_balance {u c a : ℕ} {S : Finset ℕ}
    (hbal : u * (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * ∏ q ∈ S, q) :
    oddPart u * (∏ q ∈ S, oddPart (1 + q)) ∣ c * ∏ q ∈ S, q := by
  have hb : 2 * (2 ^ a * c) * (∏ q ∈ S, q) = 2 ^ (a + 1) * (c * ∏ q ∈ S, q) := by
    rw [pow_succ]
    ac_rfl
  have h := congrArg oddPart (hbal.trans hb)
  change ordCompl[2] (u * (∏ q ∈ S, (1 + q))) = ordCompl[2] (2 ^ (a + 1) * (c * ∏ q ∈ S, q)) at h
  rw [Nat.ordCompl_mul, Nat.ordCompl_self_pow_mul _ _ Nat.prime_two] at h
  rw [← oddPart_prod]
  exact dvd_trans (dvd_of_eq h) (Nat.ordCompl_dvd _ _)

theorem twice_oddPart_shift_le {q : ℕ} (hq : Odd q) : 2 * oddPart (1 + q) ≤ q + 1 := by
  have h2 : 2 ∣ 1 + q := by
    rw [Nat.add_comm, ← even_iff_two_dvd]
    exact hq.add_one
  obtain ⟨r, hr⟩ := h2
  have hpart : oddPart (1 + q) = oddPart r := by
    rw [hr, show 2 * r = 2 ^ 1 * r by simp]
    exact Nat.ordCompl_self_pow_mul _ _ Nat.prime_two
  have hle := Nat.le_of_dvd (by omega : 0 < r) (Nat.ordCompl_dvd r 2)
  rw [hpart]
  change r / _ ≤ r at hle
  dsimp [oddPart]
  omega

theorem local_weight {x q d : ℕ} (hx : 1 ≤ x) (hq : q.Prime) (hxq : x < q)
    (hd : 0 < d) (hsize : 2*d ≤ q+1) :
    (1 + 1 / (q : ℚ)) * weightProd x q ≤
      weightProd x d * (if d = 1 then pathBound q else 1) := by
  rw [weightProd_prime x hq, weight, if_neg (by omega : ¬ q ≤ x)]
  have hx' : (0 : ℚ) < x := by exact_mod_cast (show 0 < x by omega)
  have hq' : (1 : ℚ) < q := by exact_mod_cast hq.one_lt
  have hqx : (x : ℚ) + 1 ≤ q := by exact_mod_cast (show x+1 ≤ q by omega)
  have hid : (1 + 1 / (q : ℚ)) * ((q : ℚ) / (q - 1 : ℚ)) = pathBound q := by
    unfold pathBound
    field_simp
  rw [hid]
  by_cases hroot : d = 1
  · subst d
    simp [weightProd]
  · rw [if_neg hroot, mul_one]
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime hroot
    have hpd : p ∣ d := Nat.minFac_dvd d
    have hpd' := Nat.le_of_dvd hd hpd
    have htwop : 2 * (p : ℚ) ≤ q + 1 := by exact_mod_cast (show 2*p ≤ q+1 by omega)
    have hp' : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    have hw := weightProd_dvd hx hd.ne' hpd
    rw [weightProd_prime x hp] at hw
    apply le_trans _ hw
    unfold pathBound weight
    split_ifs with hpx
    · apply (div_le_iff₀ (by linarith)).2
      field_simp
      nlinarith
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith

theorem compatible_weight_bound {x D : ℕ} (S : Finset ℕ) (d : ℕ → ℕ) (hx : 1 ≤ x)
    (hD : D ≠ 0) (hS : ∀ q ∈ S, q.Prime ∧ x < q ∧ 0 < d q ∧ 2 * d q ≤ q + 1)
    (hdvd : (∏ q ∈ S, d q) ∣ D * ∏ q ∈ S, q) :
    (∏ q ∈ S, (1 + 1 / (q : ℚ))) ≤
      weightProd x D *
        ∏ q ∈ S, (if d q = 1 then pathBound q else 1) := by
  let U := ∏ q ∈ S, weightProd x q
  let M := ∏ q ∈ S, (if d q = 1 then pathBound q else 1)
  have hpos : 0 < U := Finset.prod_pos fun q _ => lt_of_lt_of_le zero_lt_one (weightProd_bounds hx q).1
  have hM : 0 ≤ M := by
    apply Finset.prod_nonneg
    intro q hq
    have hmin : (1 : ℚ) < q := by exact_mod_cast (hS q hq).1.one_lt
    split_ifs
    · unfold pathBound
      positivity
    · norm_num
  have hlocal := Finset.prod_le_prod (s := S)
    (f := fun q : ℕ => (1 + 1 / (q : ℚ)) * weightProd x q)
    (g := fun q : ℕ => weightProd x (d q) * (if d q = 1 then pathBound q else 1))
    (fun q _ => mul_nonneg (by positivity) (le_trans zero_le_one (weightProd_bounds hx q).1))
    (fun q hq => local_weight hx (hS q hq).1 (hS q hq).2.1 (hS q hq).2.2.1 (hS q hq).2.2.2)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hlocal
  have hq0 (q : ℕ) (hq : q ∈ S) := (hS q hq).1.ne_zero
  have hprod0 := Finset.prod_ne_zero_iff.mpr hq0
  have hg := weightProd_dvd hx (mul_ne_zero hD hprod0) hdvd
  rw [weightProd_mul x hD hprod0, weightProd_finset x S d (fun q hq => (hS q hq).2.2.1.ne'),
    weightProd_finset x S (fun q => q) hq0] at hg
  apply (le_of_mul_le_mul_right (a := U) _ hpos)
  calc (∏ q ∈ S, (1 + 1 / (q : ℚ))) * U ≤ (∏ q ∈ S, weightProd x (d q)) * M := hlocal
    _ ≤ (weightProd x D * U) * M := mul_le_mul_of_nonneg_right hg hM
    _ = (weightProd x D * M) * U := by ring

theorem compatible_tail_bound {x D : ℕ} (S : Finset ℕ) (d : ℕ → ℕ) (hx : 1 ≤ x)
    (hD : D ≠ 0) (hS : ∀ q ∈ S, q.Prime ∧ x < q ∧ 0 < d q ∧ 2 * d q ≤ q + 1)
    (hdvd : (∏ q ∈ S, d q) ∣ D * ∏ q ∈ S, q) :
    (∏ q ∈ S, (1 + 1 / (q : ℚ))) ≤
      (1 + 2 / (x : ℚ)) ^ D.primeFactorsList.length *
        ∏ q ∈ S, (if d q = 1 then pathBound q else 1) := by
  apply (compatible_weight_bound S d hx hD hS hdvd).trans
  apply mul_le_mul_of_nonneg_right (weightProd_bounds hx D).2
  apply Finset.prod_nonneg
  intro q hq
  have hmin : (1 : ℚ) < q := by exact_mod_cast (hS q hq).1.one_lt
  split_ifs
  · unfold pathBound; positivity
  · norm_num

end Erdos1052.CoreBounds

namespace Erdos1052.Core625

open Erdos1052.CoreBounds

def chain (k i : ℕ) := 1 + 2 ^ i * (2 ^ k - 1)

theorem chain_cast (k i m : ℕ) :
    (chain k i : ZMod m) = 1 + 2 ^ i * (2 ^ k - 1) := by
  have h : 1 ≤ (2:ℕ)^k := Nat.one_le_pow _ _ (by decide)
  simp [chain, Nat.cast_sub h]

theorem four_power_residue (t : ℕ) : (4^(t+1) : ℕ) % 12 = 4 := by
  induction t with
  | zero => decide
  | succ t ih => rw [pow_succ, Nat.mul_mod, ih]

theorem no_prime_chain_before {k : ℕ} (hk : 12 ≤ k) :
    ¬ ∀ i : ℕ, 1 ≤ i → i ≤ k → (chain k i).Prime := by
  intro hall
  have hlarge (i : ℕ) (hi : 1 ≤ i) : 13 < chain k i := by
    have hx : 2 ^ 12 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) hk
    have hy : 2 ^ 1 ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) hi
    unfold chain
    norm_num at hx hy
    have ht : 13 < 2^k - 1 := by omega
    exact lt_trans ht (by nlinarith only [Nat.mul_le_mul_right (2 ^ k - 1) (show 1 ≤ 2^i by omega)])
  obtain ⟨m, d, hd, hkd⟩ := Nat.exists_eq_two_pow_mul_odd (show k ≠ 0 by omega)
  let u := 2 ^ m
  have hu : 1 ≤ u := Nat.one_le_pow _ _ (by decide)
  change k = u * d at hkd
  by_cases hsingle : d = 1
  · have hpower : k = 2^m := by simpa [hsingle, u] using hkd
    have hm2 : 2 ≤ m := by
      by_contra! hh
      have := Nat.pow_le_pow_right (n := 2) (by decide) (show m ≤ 1 by omega)
      omega
    rcases Nat.even_or_odd m with hm | hm
    · obtain ⟨v, hv⟩ := hm
      have hv1 : 1 ≤ v := by omega
      obtain ⟨t, ht⟩ : ∃ t, v = t+1 := ⟨v-1, by omega⟩
      have hmod : k % 12 = 4 := by
        rw [hpower, show m = 2 * (t+1) by omega, pow_mul]
        exact four_power_residue t
      have hk12 : k = 12 * (k / 12) + 4 := by omega
      have hx : (2 : ZMod 13)^k = 3 := by
        conv_lhs => rw [hk12, pow_add, pow_mul]
        rw [show (2 : ZMod 13)^12 = 1 by decide, one_pow, one_mul]
        decide
      have hdiv : 13 ∣ chain k 5 := (ZMod.natCast_eq_zero_iff _ _).1 (by
        rw [chain_cast, hx]
        decide)
      have heq := ((hall _ (by omega) (by omega)).dvd_iff_eq (by decide : 13 ≠ 1)).1 hdiv
      have := hlarge 5 (by omega)
      omega
    · obtain ⟨v, hv⟩ := hm
      have hmod : k % 3 = 2 := by
        rw [hpower, show m = 2 * v + 1 by omega, pow_succ, pow_mul,
          Nat.mul_mod, Nat.pow_mod]
        simp
      have hk3 : k + 1 = 3 * ((k+1)/3) := by omega
      have hx : (2:ZMod 7)^(k+1) = 1 := by
        conv_lhs => rw [hk3, pow_mul]
        rw [show (2 : ZMod 7)^3 = 1 by decide, one_pow]
      have hdiv : 7 ∣ chain k 1 := (ZMod.natCast_eq_zero_iff _ _).1 (by
        rw [chain_cast]
        rw [pow_succ] at hx
        linear_combination hx)
      have heq := ((hall 1 (by decide) (by omega)).dvd_iff_eq (by decide : 7 ≠ 1)).1 hdiv
      have := hlarge 1 (by decide)
      omega
  · have hd3 : 3 ≤ d := by obtain ⟨v,hv⟩ := hd; omega
    let N := 2^u + 1
    let i := 2*u-1
    have hk' : 3*u ≤ k := by rw [hkd]; nlinarith [Nat.mul_le_mul_left u hd3]
    have hi : 1 ≤ i := by dsimp [i]; omega
    have hile : i ≤ k := by dsimp [i]; omega
    have hix : i+1 = 2*u := by dsimp [i]; omega
    have hneg : (2:ZMod N)^u = -1 := by
      have hh : ((2:ZMod N)^u + 1) = 0 := by
        have hh' := ZMod.natCast_self N
        change (((2^u+1 : ℕ) : ZMod N)) = 0 at hh'
        push_cast at hh'
        exact hh'
      linear_combination hh
    have hx : (2:ZMod N)^k = -1 := by rw [hkd, pow_mul, hneg, hd.neg_one_pow]
    have hy : (2:ZMod N)^i * 2 = 1 := by
      rw [← pow_succ, hix, mul_comm 2 u, pow_mul, hneg]
      norm_num
    have hdiv : N ∣ chain k i := (ZMod.natCast_eq_zero_iff _ _).1 (by
      rw [chain_cast, hx]
      linear_combination -hy)
    have hN : 1 < N := by dsimp [N]; have := Nat.two_pow_pos u; omega
    have hexp : 2^(u+1) ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hexp
    have hge : 2 ^ 1 ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) hi
    have hu2 : 2 ≤ (2:ℕ)^u := by exact Nat.pow_le_pow_right (n := 2) (by decide) hu
    have hnq : N < chain k i := by
      dsimp [N, chain]
      have hsub : 2^k - 1 ≥ 2^u := by omega
      have hh := Nat.mul_le_mul (show 2 ≤ 2^i by simpa using hge) hsub
      omega
    have heq := ((hall i hi hile).dvd_iff_eq hN.ne').1 hdiv
    omega

theorem no_prime_chain {k : ℕ} (hk : 12 ≤ k) :
    ¬ ∀ i : ℕ, 1 ≤ i → i ≤ k+1 → (chain k i).Prime :=
  fun h => no_prime_chain_before hk (fun i hi hj => h i hi (by omega))

abbrev demand (q : ℕ) := oddPart (1 + q)
abbrev demands (T : Finset ℕ) := ∏ q ∈ T, demand q
abbrev primesProduct (T : Finset ℕ) := ∏ q ∈ T, q
abbrev primeSupport (T : Finset ℕ) := ∀ q ∈ T, q.Prime ∧ q ≠ 2

def Splits (A B D : ℕ) (R : Finset ℕ) : Prop :=
  ∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = R ∧ d * e = D ∧
    A * demands T = d * primesProduct T ∧ B * demands U = e * primesProduct U

theorem split_support (R : Finset ℕ) {A B D : ℕ} (hR : primeSupport R)
    (hbal : A * B * demands R = D * primesProduct R) : Splits A B D R := by
  induction R using Finset.strongInductionOn generalizing A B with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with hr | hr
    · subst R
      exact ⟨∅, ∅, A, B, by simp, by simp, by simpa using hbal, by simp, by simp⟩
    let p := R.max' hr
    have hp : p ∈ R := Finset.max'_mem R hr
    have hprime := (hR p hp).1
    have hnot : ¬ p ∣ demands R := by
      intro h
      apply OMA.R_Erdos1052_erdos_1052_R2.max_not_dvd_shift hr hR
      exact h.trans (Finset.prod_dvd_prod_of_dvd _ _ fun q _ => Nat.ordCompl_dvd (1+q) 2)
    have hdiv : p ∣ A * B := by
      have h : p ∣ D * primesProduct R := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp) D
      rw [← hbal] at h
      exact (hprime.dvd_mul.mp h).resolve_right hnot
    have leftCase (a b : ℕ) (hb : a * b * demands R = D * primesProduct R) (hpa : p ∣ a) :
        Splits a b D R := by
      obtain ⟨w, rfl⟩ := hpa
      have hrem : w * demand p * b * demands (R.erase p) = D * primesProduct (R.erase p) := by
        apply Nat.eq_of_mul_eq_mul_left hprime.pos
        calc p * (w * demand p * b * demands (R.erase p))
            = (p*w) * b * (demand p * demands (R.erase p)) := by ac_rfl
          _ = (p*w) * b * demands R := by rw [Finset.mul_prod_erase R demand hp]
          _ = D * primesProduct R := hb
          _ = p * (D * primesProduct (R.erase p)) := by
            rw [show primesProduct R = p * primesProduct (R.erase p) from
              (Finset.mul_prod_erase R (fun q : ℕ => q) hp).symm]
            ac_rfl
      obtain ⟨T,U,d,e,hdis,heq,hde,ht,hu⟩ := ih (R.erase p) (Finset.erase_ssubset hp)
        (fun q hq => hR q (Finset.mem_of_mem_erase hq)) hrem
      have hout : p ∉ T ∪ U := by simp [heq]
      have hT : p ∉ T := fun h => hout (Finset.mem_union_left U h)
      have hU : p ∉ U := fun h => hout (Finset.mem_union_right T h)
      refine ⟨insert p T,U,d,e,Finset.disjoint_insert_left.mpr ⟨hU,hdis⟩, ?_,hde, ?_,hu⟩
      · rw [Finset.insert_union, heq, Finset.insert_erase hp]
      · change p*w * (∏ q ∈ insert p T, demand q) = d * ∏ q ∈ insert p T, q
        rw [Finset.prod_insert hT, Finset.prod_insert hT]
        change p*w * (demand p * demands T) = d * (p * primesProduct T)
        calc p*w * (demand p * demands T) = p * (w * demand p * demands T) := by ac_rfl
          _ = p * (d * primesProduct T) := by rw [ht]
          _ = d * (p * primesProduct T) := by ac_rfl
    rcases hprime.dvd_mul.mp hdiv with ha | hb
    · exact leftCase A B hbal ha
    · obtain ⟨T,U,d,e,hd,he,hde,ht,hu⟩ := leftCase B A (by simpa [mul_comm B A] using hbal) hb
      exact ⟨U,T,e,d,hd.symm, (Finset.union_comm U T).trans he, (Nat.mul_comm e d).trans hde, hu, ht⟩

abbrev gain (q : ℕ) : ℚ := 1 + 1 / (q : ℚ)
abbrev abundancy (T : Finset ℕ) : ℚ := ∏ q ∈ T, gain q

theorem gain_one_le (q : ℕ) : 1 ≤ gain q :=
  le_add_of_nonneg_right (by positivity)

theorem gain_le_total {T : Finset ℕ} {q : ℕ} (hq : q ∈ T) : gain q ≤ abundancy T := by
  have h : 1 ≤ abundancy (T.erase q) := Finset.one_le_prod fun r _ => gain_one_le r
  calc gain q = gain q * 1 := (mul_one _).symm
    _ ≤ gain q * abundancy (T.erase q) := mul_le_mul_of_nonneg_left h (zero_le_one.trans (gain_one_le _))
    _ = abundancy T := Finset.mul_prod_erase T gain hq

theorem prime_mem_of_dvd {R : Finset ℕ} (hr : primeSupport R) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ primesProduct R) : p ∈ R := by
  obtain ⟨q,hq,hdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hd
  simpa only [((hr q hq).1.dvd_iff_eq hp.ne_one).mp hdiv] using hq

theorem excludes_chain_support {k t : ℕ} (hk : 12 ≤ k) (hkt : k ≤ t)
    {T : Finset ℕ} (hp : primeSupport T) (hbal : chain k t * demands T = primesProduct T)
    (hlarge : ∀ q ∈ T, 2^k ≤ q) (hasq : chain k t < (2*(2^k-1)+1)^2) : False := by
  let X := 2^k
  let Y := X-1
  let A := chain k t
  have hX : 2 ≤ X := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ k by omega)
  have hY : 1 ≤ Y := by dsimp [Y]; omega
  have ha1 : 1 < A := by
    change 1 < 1+2^t*Y
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.two_pow_pos _) hY)
  change A * demands T = primesProduct T at hbal
  change A < (2*Y+1)^2 at hasq
  have hT : T.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    rintro rfl
    simp at hbal
    omega
  let r := T.min' hT
  have hr : r ∈ T := Finset.min'_mem T hT
  have hdp (q : ℕ) (hq : q ∈ T) : demand q ∣ primesProduct T := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem demand hq) A
  have hdr : demand r = 1 := by
    by_contra hn
    obtain ⟨p, hprime, hd⟩ := Nat.exists_prime_and_dvd hn
    have hmem := prime_mem_of_dvd hp hprime (hd.trans (hdp r hr))
    have hle : r ≤ p := Finset.min'_le T p hmem
    have hdo := twice_oddPart_shift_le ((hp _ hr).1.odd_of_ne_two (hp _ hr).2)
    have hpd := Nat.le_of_dvd (Nat.ordCompl_pos 2 (by omega : 1 + r ≠ 0)) hd
    change p ≤ demand r at hpd
    change 2 * demand r ≤ r+1 at hdo
    have := (hp r hr).1.two_le
    omega
  have rootpow := Nat.ordProj_mul_ordCompl_eq_self (1+r) 2
  change 2 ^ (1+r).factorization 2 * demand r = 1+r at rootpow
  rw [hdr,mul_one] at rootpow
  have hkr : k < (1+r).factorization 2 := by
    by_contra! he
    have hh := Nat.pow_le_pow_right (n := 2) (by decide) he
    rw [rootpow] at hh
    have := hlarge r hr
    change _ ≤ X at hh
    omega
  have hh := Nat.pow_le_pow_right (n := 2) (by decide) (show k+1 ≤ (1+r).factorization 2 by omega)
  rw [rootpow, pow_succ] at hh
  change X*2 ≤ 1+r at hh
  have hmin (p : ℕ) (h : p ∈ T) : 2*Y+1 ≤ p := by
    have hle : r ≤ p := Finset.min'_le T p h
    omega
  have small (v : ℕ) (hv : 1 < v) (hs : v < (2*Y+1)^2) (hd : v ∣ primesProduct T) : v ∈ T := by
    apply prime_mem_of_dvd hp _ hd
    by_contra hnp
    have hmf := prime_mem_of_dvd hp (Nat.minFac_prime hv.ne') ((Nat.minFac_dvd v).trans hd)
    have hlow := Nat.pow_le_pow_left (hmin _ hmf) 2
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < v) hnp
    omega
  have hA : A ∈ T := small A ha1 hasq (hbal ▸ dvd_mul_right _ _)
  have hchain (i : ℕ) (hi : i ≤ t) : 1 ≤ i → chain k i ∈ T := by
    induction hi using Nat.decreasingInduction with
    | self => exact fun _ => hA
    | of_succ i hi ih =>
      intro hi1
      have hcur := ih (by omega : 1 ≤ i+1)
      have h1 : 1 < chain k i := by
        change 1 < 1 + 2^i*Y
        have := Nat.two_pow_pos i
        exact Nat.lt_add_of_pos_right (Nat.mul_pos this (by omega))
      have hle : chain k i ≤ A := by
        change 1 + 2^i * Y ≤ 1 + 2^t * Y
        gcongr
        omega
      have hodd : ¬ 2 ∣ chain k i := by
        have h2i : 2 ∣ 2^i := dvd_pow_self _ (by omega)
        change ¬ 2 ∣ 1 + 2^i * Y
        have hmul := dvd_mul_of_dvd_left h2i Y
        exact fun h => (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_iff_left hmul).mpr h)
      have hd : demand (chain k (i+1)) = chain k i := by
        have hs : 1+chain k (i+1) = 2^1 * chain k i := by unfold chain; rw [pow_succ]; ring
        dsimp only [demand, oddPart]
        rw [hs]
        exact Nat.ordCompl_pow_mul_of_not_dvd 1 Nat.prime_two hodd
      exact small _ h1 (lt_of_le_of_lt hle hasq) (hd ▸ hdp _ hcur)
  exact no_prime_chain_before hk (fun i hi hj => (hp _ (hchain i (hj.trans hkt) hi)).1)

end Erdos1052.Core625

namespace Erdos1052.Core625

open Erdos1052.CoreBounds

abbrev shifted (S : Finset ℕ) := ∏ q ∈ S, (1+q)
abbrev twoCount (S : Finset ℕ) := ∑ q ∈ S, (1+q).factorization 2

theorem abundancy_cross {S : Finset ℕ} (hp : primeSupport S) :
    abundancy S * (primesProduct S : ℚ) = (shifted S : ℚ) := by
  simp only [primesProduct, shifted, Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have H : (q : ℚ) ≠ 0 := by exact_mod_cast (hp q hq).1.ne_zero
  unfold gain
  field_simp
  ring

theorem shifted_eq (S : Finset ℕ) : shifted S = 2^twoCount S * demands S := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun q _ => (Nat.ordProj_mul_ordCompl_eq_self (1+q) 2).symm)

theorem group_ratio {S : Finset ℕ} (hp : primeSupport S) {A j : ℕ}
    (hb : A * demands S = 5^j * primesProduct S) :
    (A : ℚ) * abundancy S = (2:ℚ)^twoCount S * 5^j := by
  have h : (A : ℚ) * (demands S : ℚ) = (5 : ℚ)^j * (primesProduct S : ℚ) := by exact_mod_cast hb
  have hz : primesProduct S ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hp q hq).1.ne_zero)
  have hzn : (primesProduct S : ℚ) ≠ 0 := by exact_mod_cast hz
  apply mul_right_cancel₀ hzn
  rw [mul_assoc, abundancy_cross hp, shifted_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc (A : ℚ) * (2 ^ twoCount S * (demands S : ℚ))
      = 2 ^ twoCount S * (A * (demands S : ℚ)) := by ring
    _ = _ := by rw [h]; ring

end Erdos1052.Core625

namespace Erdos1052.Core625

open Erdos1052.CoreBounds

def mersenneFactor (t : ℕ) : ℚ := (2:ℚ)^t / (2^t-2)
def mersenneBound (t : ℕ) : ℚ := (2:ℚ)^t / (2^t-4)

theorem large_mersenne_product (K : Finset ℕ) {s : ℕ} (hs : 13 ≤ s)
    (hK : ∀ t ∈ K, s ≤ t) : (∏ t ∈ K, mersenneFactor t) ≤ mersenneBound s := by
  induction K using Finset.strongInductionOn generalizing s with
  | _ K ih =>
    have hs0 : (4:ℚ) < 2^s := lt_of_lt_of_le (by norm_num : (4:ℚ) < 2^13)
      (pow_le_pow_right₀ (by norm_num) hs)
    rcases K.eq_empty_or_nonempty with hk | hk
    · subst K
      simp only [Finset.prod_empty, mersenneBound]
      apply (le_div_iff₀ (by linarith)).2
      linarith
    let t := K.min' hk
    have ht := Finset.min'_mem K hk
    have hst : s ≤ t := hK t ht
    have hpow : (2:ℚ)^s ≤ 2^t := pow_le_pow_right₀ (by norm_num) hst
    have hinc : ∀ j ∈ K.erase t, t+1 ≤ j := by
      intro j hj
      obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
      have := Finset.min'_le K j hj
      change t ≤ j at this
      omega
    have hrec := ih (K.erase t) (Finset.erase_ssubset ht) (s := t+1) (by omega) hinc
    rw [← Finset.mul_prod_erase K mersenneFactor ht]
    calc mersenneFactor t * (∏ j ∈ K.erase t, mersenneFactor j)
        ≤ mersenneFactor t * mersenneBound (t+1) :=
          mul_le_mul_of_nonneg_left hrec (div_nonneg (by positivity) (by linarith))
      _ ≤ mersenneBound t := by
        unfold mersenneFactor mersenneBound
        have h2 : 0 < (2:ℚ)^t-2 := by linarith
        have h4 : 0 < (2:ℚ)^t*2-4 := by linarith
        rw [pow_succ, div_mul_div_comm, div_le_div_iff₀ (mul_pos h2 h4) (by linarith)]
        nlinarith
      _ ≤ mersenneBound s := by
        unfold mersenneBound
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith

end Erdos1052.Core625

namespace Erdos1052.OddExponent

open Erdos1052.Core625 Erdos1052.CoreBounds

/-- A factor with no remaining core divisor has exactly the displayed 2-adic size. -/
theorem neutral_size {T : Finset ℕ} (hp : primeSupport T) {s w A : ℕ}
    (hs : 2 ≤ s) (hw : 2*s ≤ w)
    (hA : A*(2^s+1) = 2^s*2^w+1)
    (hd : A*demands T = primesProduct T) (hb : abundancy T < 2) :
    (A:ℚ)*abundancy T = 2^w ∧ (∀ q ∈ T, 2^s < q) := by
  let Y : ℚ := 2^s
  let L : ℚ := 2^w
  have hY : (4:ℚ) ≤ Y := calc
    (4:ℚ) = 2^2 := by norm_num
    _ ≤ Y := pow_le_pow_right₀ (by norm_num) hs
  have hL : Y^2 ≤ L := by
    dsimp [Y,L]
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ha : (A:ℚ)*(Y+1) = Y*L+1 := by dsimp [Y,L]; exact_mod_cast hA
  have large : 1 < L := by nlinarith [sq_nonneg (Y-4)]
  have hlt : (A:ℚ) < L := by
    apply (lt_of_mul_lt_mul_right (a:=Y+1) _ (by linarith))
    nlinarith
  have hgt : L < 2*(A:ℚ) := by
    apply (lt_of_mul_lt_mul_right (a:=Y+1) _ (by linarith))
    nlinarith [mul_nonneg (show 0 ≤ Y-1 by linarith) (show 0 ≤ L by linarith)]
  have eq : (A:ℚ)*abundancy T = 2^twoCount T := by
    simpa using group_ratio hp (j:=0) (by simpa using hd)
  have hlow := mul_le_mul_of_nonneg_left
    (Finset.one_le_prod (s:=T) fun q _ => gain_one_le q) (show 0 ≤ (A:ℚ) by positivity)
  have hhigh := mul_lt_mul_of_pos_left hb (show 0 < (A:ℚ) by linarith)
  have he : twoCount T = w := by
    rcases lt_trichotomy (twoCount T) w with h|h|h
    · have hx : (2:ℚ)^(twoCount T+1) ≤ L := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at hx
      linarith
    · exact h
    · have hx : (2:ℚ)^(w+1) ≤ 2^twoCount T := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at hx
      change L*2 ≤ _ at hx
      linarith
  rw [he] at eq
  refine ⟨eq,?_⟩
  intro q hq
  by_contra! hn
  have hnq : (q:ℚ) ≤ Y := by dsimp [Y]; exact_mod_cast hn
  have qpos : 0 < (q:ℚ) := by exact_mod_cast (hp q hq).1.pos
  have hg := mul_le_mul_of_nonneg_left (gain_le_total hq) (show 0 ≤ (A:ℚ) by positivity)
  rw [eq] at hg
  change (A:ℚ)*(1+1/(q:ℚ)) ≤ L at hg
  have hg' := (mul_le_mul_iff_of_pos_right qpos).mpr hg
  field_simp at hg'
  nlinarith [mul_nonneg (sub_nonneg.mpr hnq) (sub_nonneg.mpr hlt.le)]

theorem neutral_root_tail {T : Finset ℕ} (hp : primeSupport T) {s : ℕ}
    (hs : 13 ≤ s) (heven : Even s) (hcomp : ¬(2^(s+1)-1 : ℕ).Prime)
    (hb : ∀ q ∈ T, 2^s < q) (hd : demands T ∣ primesProduct T) :
    abundancy T ≤ mersenneBound (s+3) := by
  let R := T.filter (fun q => demand q = 1)
  let t := fun q : ℕ => (1+q).factorization 2
  have hR (q : ℕ) (hq : q ∈ R) : q ∈ T ∧ demand q = 1 := Finset.mem_filter.mp hq
  have hpow (q : ℕ) (hq : q ∈ R) : 2 ^ t q = 1+q := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    change 2 ^ t q * demand q = 1+q at h
    simpa only [(hR q hq).2,mul_one] using h
  have hinj : Set.InjOn t R := by
    intro q hq p hp he
    have h1 := hpow q hq
    have h2 := hpow p hp
    rw [show t q = t p from he] at h1
    omega
  have hmin (q : ℕ) (hq : q ∈ R) : s+3 ≤ t q := by
    have hv := hpow q hq
    have hval : 2^t q - 1 = q := by omega
    have hq' := (hp q (hR q hq).1).1
    have ht : s < t q := by
      by_contra! hn
      have := Nat.pow_le_pow_right (n:=2) (by decide) hn
      have := hb q (hR q hq).1
      omega
    have h1 : t q ≠ s+1 := by
      intro he
      rw [he] at hval
      exact hcomp (hval ▸ hq')
    have hprime : (t q).Prime := Nat.Prime.of_mersenne (by simpa [mersenne,hval] using hq')
    have hodd := hprime.odd_of_ne_two (by omega)
    obtain ⟨j,hj⟩ := hodd
    obtain ⟨k,hk⟩ := heven
    omega
  have hid (q : ℕ) (hq : q ∈ R) : pathBound q = mersenneFactor (t q) := by
    have hv : (2:ℚ) ^ t q = 1+q := by exact_mod_cast hpow q hq
    unfold pathBound mersenneFactor
    rw [hv]
    congr 1 <;> ring
  have hweight := compatible_tail_bound T demand (x:=1) (D:=1) (by decide) (by decide)
    (fun q hq => ⟨(hp q hq).1,(hp q hq).1.one_lt,Nat.ordCompl_pos 2 (by omega),
      twice_oddPart_shift_le ((hp q hq).1.odd_of_ne_two (hp q hq).2)⟩) (by simpa using hd)
  have hr : abundancy T ≤ ∏ q ∈ R, pathBound q := by
    simpa [R, Finset.prod_filter, abundancy, gain] using hweight
  apply hr.trans
  have heq : (∏ q ∈ R, pathBound q) = ∏ j ∈ R.image t, mersenneFactor j := by
    rw [Finset.prod_image hinj]
    exact Finset.prod_congr rfl hid
  rw [heq]
  apply large_mersenne_product (R.image t) (by omega)
  intro j hj
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
  exact hmin q hq

/-- Any such quotient requires at least one prime factor of the repeated core. -/
theorem nonneutral_block {T : Finset ℕ} (hp : primeSupport T) {A D s w : ℕ}
    (hs : 16 ≤ s) (heven : Even s) (hcomp : ¬(2^(s+1)-1 : ℕ).Prime)
    (hw : 2*s ≤ w) (hA : A*(2^s+1) = 2^s*2^w+1)
    (hd : A*demands T = D*primesProduct T) (hb : abundancy T < 2) : D ≠ 1 := by
  rintro rfl
  rw [one_mul] at hd
  obtain ⟨heq,hq⟩ := neutral_size hp (by omega) hw hA hd hb
  have ht := neutral_root_tail hp (by omega) heven hcomp hq
    (show demands T ∣ primesProduct T from hd ▸ dvd_mul_left _ _)
  let Y : ℚ := 2^s
  let L : ℚ := 2^w
  have hy : (4:ℚ) ≤ Y := calc
    (4:ℚ) = 2^2 := by norm_num
    _ ≤ Y := pow_le_pow_right₀ (by norm_num) (show 2 ≤ s by omega)
  have hl : Y^2 ≤ L := by
    dsimp [Y,L]; rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ha : (A:ℚ)*(Y+1) = Y*L+1 := by dsimp [Y,L]; exact_mod_cast hA
  change (A:ℚ)*abundancy T = L at heq
  unfold mersenneBound at ht
  rw [pow_add] at ht
  change abundancy T ≤ Y*8/(Y*8-4) at ht
  have hprod := mul_le_mul_of_nonneg_left
    ((le_div_iff₀ (show 0<Y*8-4 by linarith)).mp ht) (show 0 ≤ (A:ℚ) by positivity)
  have hlin : L*(2*Y-1) ≤ (A:ℚ)*2*Y := by nlinarith only [hprod, heq, congrArg (fun x => x*Y) heq]
  have hh := mul_le_mul_of_nonneg_right hlin (show 0 ≤ Y+1 by linarith)
  nlinarith [congrArg (fun x => x*Y) ha, mul_nonneg (show 0≤Y-1 by linarith) (sub_nonneg.mpr hl),
    mul_nonneg (show 0 ≤ Y-3 by linarith) (sq_nonneg Y), sq_nonneg (Y-2)]

/-- A cubic quotient must use a core divisor even when the first Mersenne candidate is prime. -/
theorem nonneutral_cubic {T : Finset ℕ} (hp : primeSupport T) {s D : ℕ}
    (hs : 16 ≤ s) (hd : chain s s * demands T = D * primesProduct T)
    (hb : abundancy T < 2) : D ≠ 1 := by
  rintro rfl
  rw [one_mul] at hd
  let X := 2^s
  let Z := X-1
  have hx : 2 ≤ X := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ s by omega)
  have hz : X = Z+1 := by dsimp [Z]; omega
  have ha : chain s s * (2^s+1) = 2^s*2^(2*s)+1 := by
    rw [show 2^(2*s)=(2^s)^2 by rw [Nat.mul_comm 2 s,pow_mul]]
    change (1+X*Z)*(X+1)=X*X^2+1
    rw [hz]; ring
  obtain ⟨_,hgt⟩ := neutral_size hp (by omega) (le_refl _) ha hd hb
  apply excludes_chain_support (k:=s) (t:=s) (by omega) (le_refl _) hp hd (fun q h => (hgt q h).le)
  change 1+X*Z < (2*Z+1)^2
  rw [hz]
  nlinarith [show 1 ≤ Z by omega]

def requiresCore (A : ℕ) : Prop := ∀ (T : Finset ℕ), primeSupport T →
  ∀ D : ℕ, A*demands T = D*primesProduct T → abundancy T < 2 → D ≠ 1

/-- Charge each required factor separately using the decreasing-prime partition.
    The common divisor g of the base factor and the core remains available at every split. -/
theorem count_required (As : List ℕ) {S : Finset ℕ} {C D g : ℕ}
    (hAs : ∀ A ∈ As, requiresCore A) (hp : primeSupport S) (hb : abundancy S < 2)
    (hD : D ≠ 0) (hg : g ∣ C) (hcop : ∀ q ∈ S, ¬ q ∣ g)
    (hd : As.prod*C*demands S = D*primesProduct S) :
    As.length + g.primeFactorsList.length ≤ D.primeFactorsList.length := by
  induction As generalizing S D with
  | nil =>
    simp only [List.prod_nil, one_mul] at hd
    have hh : g ∣ D*primesProduct S := hd ▸ dvd_mul_of_dvd_left hg _
    have hc : g.Coprime (primesProduct S) := Nat.coprime_prod_right_iff.mpr
      (fun q hq => ((hp q hq).1.coprime_iff_not_dvd.mpr (hcop q hq)).symm)
    simpa using (Nat.primeFactorsList_sublist_of_dvd (hc.dvd_of_dvd_mul_right hh) hD).length_le
  | cons A As ih =>
    have hsplit := split_support S hp
      (show A*(As.prod*C)*demands S = D*primesProduct S by
        simpa only [List.prod_cons, mul_assoc] using hd)
    obtain ⟨T,U,d,e,hdis,hunion,hde,ht,hu⟩ := hsplit
    have hT : T ⊆ S := hunion ▸ Finset.subset_union_left
    have hU : U ⊆ S := hunion ▸ Finset.subset_union_right
    have mag {V : Finset ℕ} (hs : V ⊆ S) : abundancy V < 2 :=
      (Finset.prod_le_prod_of_subset_of_one_le hs (fun q _ => zero_le_one.trans (gain_one_le q))
        (fun q _ _ => gain_one_le q)).trans_lt hb
    have hd1 := hAs A List.mem_cons_self T (fun q h => hp q (hT h)) d ht (mag hT)
    have hd0 : d ≠ 0 := fun H => hD (by simpa [H] using hde.symm)
    have he0 : e ≠ 0 := fun H => hD (by simpa [H] using hde.symm)
    have hlen : 0 < d.primeFactorsList.length := List.length_pos_iff.mpr
      ((Nat.primeFactorsList_ne_nil d).mpr (by omega))
    have hrec := ih (fun t ht => hAs t (List.mem_cons_of_mem A ht))
      (fun q h => hp q (hU h)) (mag hU) he0 (fun q h => hcop q (hU h)) hu
    have hsum := (Nat.perm_primeFactorsList_mul hd0 he0).length_eq
    simp only [List.length_append,hde] at hsum
    simp only [List.length_cons]
    omega

theorem cubic_identity (s : ℕ) : chain s s * (2^s+1) = 2^(s*3)+1 := by
  let X := 2^s
  let Z := X-1
  have hx : 0 < X := Nat.two_pow_pos _
  have hz : X = Z+1 := by dsimp [Z]; omega
  rw [pow_mul]
  change (1+X*Z)*(X+1)=X^3+1
  rw [hz]; ring

def cubicLayers (s : ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 => chain (s*3^i) (s*3^i) :: cubicLayers s i

theorem cubic_product (s t : ℕ) : (cubicLayers s t).prod*(2^s+1) = 2^(s*3^t)+1 := by
  induction t with
  | zero => simp [cubicLayers]
  | succ i ih =>
    rw [cubicLayers,List.prod_cons,mul_assoc,ih,cubic_identity,pow_succ,← Nat.mul_assoc]

theorem cubic_length (s t : ℕ) : (cubicLayers s t).length = t := by
  induction t with
  | zero => rfl
  | succ i ih => simp [cubicLayers,ih]

theorem cubic_required {s : ℕ} (hs : 16 ≤ s) (t : ℕ) : ∀ A ∈ cubicLayers s t, requiresCore A := by
  induction t with
  | zero => simp [cubicLayers]
  | succ i ih =>
    intro A hA
    rcases List.mem_cons.mp hA with rfl | ht
    · intro T hT D hd hb
      exact nonneutral_cubic hT (hs.trans (Nat.le_mul_of_pos_right _ (by positivity))) hd hb
    · exact ih _ ht

theorem three_exponent_bound {s t J C c : ℕ} (hs : 16 ≤ s) (hj : Odd J)
    {S : Finset ℕ} (hp : primeSupport S) (hb : abundancy S < 2)
    (hc : c ≠ 0) (hout : ∀ q ∈ S, ¬q ∣ c)
    (hd : C*(2^(s*3^t*J)+1)*demands S = c*primesProduct S) :
    t + (c.gcd (C*(2^s+1))).primeFactorsList.length ≤ c.primeFactorsList.length := by
  have hf : 2^(s*3^t)+1 ∣ 2^(s*3^t*J)+1 := by
    rw [pow_mul (2:ℕ) (s*3^t) J]
    simpa only [one_pow] using hj.nat_add_dvd_pow_add_pow (2^(s*3^t)) 1
  obtain ⟨z,hz⟩ := hf
  let g := c.gcd (C*(2^s+1))
  have htag : g ∣ (C*(2^s+1))*z := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have hfull : (cubicLayers s t).prod * (C*(2^s+1)*z) * demands S = c*primesProduct S := by
    calc _ = C * (((cubicLayers s t).prod*(2^s+1))*z)*demands S := by ac_rfl
      _ = _ := by rw [cubic_product,← hz]; exact hd
  have h := count_required (cubicLayers s t) (cubic_required hs t) hp hb hc htag
    (fun q hq hdiv => hout q hq (hdiv.trans (Nat.gcd_dvd_left _ _))) hfull
  simpa only [cubic_length] using h

theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    sigmaU (2^a*c) = (2^a+1)*sigmaU c := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply,eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  unfold sigmaU
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

theorem normalize {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0)
    {S : Finset ℕ} (hp : ∀ q ∈ S, q.Prime ∧ ¬q ∣ 2^a*c)
    (hd : sigmaU (2^a*c)*shifted S = 2*(2^a*c)*primesProduct S) :
    primeSupport S ∧ (∀ q ∈ S, ¬ q ∣ c) ∧ abundancy S < 2 ∧
    oddPart (sigmaU c)*(2^a+1)*demands S = c*primesProduct S := by
  have h2d : 2 ∣ 2^a*c := dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _
  have hs : primeSupport S := fun q hq =>
    ⟨(hp q hq).1, fun he => (hp q hq).2 (he ▸ h2d)⟩
  have hcop (q : ℕ) (hq : q ∈ S) (hu : q ∣ c) : False := (hp q hq).2 (dvd_mul_of_dvd_right hu _)
  rw [sigma_power_two_times ha hc hc0] at hd
  refine ⟨hs,hcop,?_,?_⟩
  · have hsig : c ≤ sigmaU c := calc
      c = _ := (OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hc0).symm
      _ ≤ _ := Finset.prod_le_prod' (fun q _ => Nat.le_add_left _ _)
    have hcQ : (0:ℚ) < c := by exact_mod_cast (Nat.pos_of_ne_zero hc0)
    have hsQ : (c:ℚ) ≤ sigmaU c := by exact_mod_cast hsig
    have hprod : 0 < (primesProduct S:ℚ) := by exact_mod_cast (Finset.prod_pos fun q hq => (hs q hq).1.pos)
    have hh : ((2:ℚ)^a+1)*(sigmaU c:ℚ)*(shifted S:ℚ) =
        2*(2^a*(c:ℚ))*(primesProduct S:ℚ) := by exact_mod_cast hd
    rw [← abundancy_cross hs,← mul_assoc] at hh
    have ht := mul_right_cancel₀ hprod.ne' hh
    by_contra! hn
    have h1 := mul_le_mul_of_nonneg_left hn (show (0:ℚ) ≤ (2^a+1)*(sigmaU c:ℚ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hsQ (show (0:ℚ) ≤ 2^a by positivity)
    linarith
  · have mult (u v : ℕ) : oddPart (u*v) = oddPart u * oddPart v := Nat.ordCompl_mul _ _ _
    have strip (j u : ℕ) : oddPart (2^j*u)=oddPart u := Nat.ordCompl_self_pow_mul _ _ Nat.prime_two
    have hr : 2*(2^a*c)*primesProduct S = 2^(a+1)*(c*primesProduct S) := by rw [pow_succ]; ac_rfl
    have H := congrArg oddPart (hd.trans hr)
    have hM : ¬2 ∣ 2^a+1 := by have := dvd_pow_self 2 ha.ne'; omega
    have hm : oddPart (2^a+1)=2^a+1 := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (.inr hM)
    have hodd : oddPart c=c := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
      (.inr (by obtain ⟨i,hi⟩ := hc; omega))
    have hpr : oddPart (primesProduct S) = primesProduct S := by
      apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
      right
      intro h
      obtain ⟨q,hq,hq2⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp h
      exact (hs q hq).2 (((hs q hq).1.dvd_iff_eq (by decide : 2 ≠ 1)).mp hq2)
    rw [mult,mult (2^a+1),strip,mult c,hm,hodd,hpr] at H
    have hop : oddPart (shifted S)=demands S := oddPart_prod S _
    simpa only [hop,mul_comm (2^a+1) (oddPart (sigmaU c))] using H

end Erdos1052.OddExponent
namespace SquareGap
open Erdos1052.CoreBounds Erdos1052.Core625
private theorem root_product (K : Finset ℕ) {s : ℕ} (hs : 3 ≤ s)
    (hK : ∀ t ∈ K, s ≤ t) : (∏ t ∈ K, mersenneFactor t) ≤ mersenneBound s := by
  induction K using Finset.strongInductionOn generalizing s with
  | _ K ih =>
    have hs0 : (4:ℚ) < 2^s := lt_of_lt_of_le (by norm_num : (4:ℚ) < 2^3)
      (pow_le_pow_right₀ (by norm_num) hs)
    rcases K.eq_empty_or_nonempty with hk | hk
    · subst K
      simp only [Finset.prod_empty, mersenneBound]
      apply (le_div_iff₀ (by linarith)).2
      linarith
    let t := K.min' hk
    have ht := Finset.min'_mem K hk
    have hst : s ≤ t := hK t ht
    have hpow : (2:ℚ)^s ≤ 2^t := pow_le_pow_right₀ (by norm_num) hst
    have hinc : ∀ j ∈ K.erase t, t+1 ≤ j := by
      intro j hj
      obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
      have := Finset.min'_le K j hj
      change t ≤ j at this
      omega
    have hrec := ih (K.erase t) (Finset.erase_ssubset ht) (s := t+1) (by omega) hinc
    rw [← Finset.mul_prod_erase K mersenneFactor ht]
    calc mersenneFactor t * (∏ j ∈ K.erase t, mersenneFactor j)
        ≤ mersenneFactor t * mersenneBound (t+1) :=
          mul_le_mul_of_nonneg_left hrec (div_nonneg (by positivity) (by linarith))
      _ ≤ mersenneBound t := by
        unfold mersenneFactor mersenneBound
        have h2 : 0 < (2:ℚ)^t-2 := by linarith
        have h4 : 0 < (2:ℚ)^t*2-4 := by linarith
        rw [pow_succ, div_mul_div_comm, div_le_div_iff₀ (mul_pos h2 h4) (by linarith)]
        nlinarith
      _ ≤ mersenneBound s := by
        unfold mersenneBound
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith


theorem pool_factors (pool : List ℕ) (hl : ∀ p∈pool,p.Prime) :
    pool.prod≠0 ∧ pool.prod.primeFactorsList.length=pool.length := by
  induction pool with
  | nil => simp
  | cons p l ih =>
    have pp := hl p (by simp)
    obtain ⟨pos,len⟩ := ih (fun q hq => hl q (by simp [hq]))
    have sizes := (Nat.perm_primeFactorsList_mul pp.ne_zero pos).length_eq
    simp only [List.length_append,Nat.primeFactorsList_prime pp,List.length_singleton,len] at sizes
    simp only [List.prod_cons,List.length_cons]
    exact ⟨mul_ne_zero pp.ne_zero pos,by omega⟩

theorem suffix_bound (T : Finset ℕ) (pool : List ℕ) (hp : primeSupport T)
    (hl : ∀ p∈pool,p.Prime) {x s : ℕ} (hx : 1≤x) (hs : 3≤ s) (start : 2^(s-1)≤x+1)
    (hb : ∀ q∈T,x<q) (hd : demands T∣pool.prod*primesProduct T) :
    abundancy T ≤ (1+2/(x:ℚ))^pool.length*mersenneBound s := by
  obtain ⟨hpPos,len⟩ := pool_factors pool hl
  let R := T.filter (fun q => demand q = 1)
  let t := fun q : ℕ => (1+q).factorization 2
  have hR (q : ℕ) (hq : q ∈ R) : q ∈ T ∧ demand q = 1 := Finset.mem_filter.mp hq
  have hpow (q : ℕ) (hq : q ∈ R) : 2 ^ t q = 1+q := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    change 2 ^ t q * demand q = 1+q at h
    simpa only [(hR q hq).2,mul_one] using h
  have hinj : Set.InjOn t R := by
    intro q hq p hp he
    have h1 := hpow q hq
    have h2 := hpow p hp
    rw [show t q = t p from he] at h1
    omega
  have hmin (q : ℕ) (hq : q∈R) : s≤t q := by
    have powEq := hpow q hq
    have large := hb q (hR q hq).1
    by_contra! no
    have up := Nat.pow_le_pow_right (n:=2) (by decide) (show t q≤ s-1 by omega)
    omega
  have hid (q : ℕ) (hq : q ∈ R) : pathBound q = mersenneFactor (t q) := by
    have hv : (2:ℚ) ^ t q = 1+q := by exact_mod_cast hpow q hq
    unfold pathBound mersenneFactor
    rw [hv]
    congr 1 <;> ring
  have hweight := compatible_tail_bound T demand hx hpPos
    (fun q hq => ⟨(hp q hq).1,hb q hq,Nat.ordCompl_pos 2 (by omega),
      twice_oddPart_shift_le ((hp q hq).1.odd_of_ne_two (hp q hq).2)⟩) hd
  have hr : abundancy T ≤ (1+2/(x:ℚ))^pool.length * ∏ q∈R,pathBound q := by
    simpa [R,Finset.prod_filter,abundancy,gain,len] using hweight
  apply hr.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have heq : (∏ q ∈ R, pathBound q) = ∏ j ∈ R.image t, mersenneFactor j := by
    rw [Finset.prod_image hinj]
    exact Finset.prod_congr rfl hid
  rw [heq]
  apply root_product (R.image t) hs
  intro j hj
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
  exact hmin q hq

end SquareGap

namespace SquareGap
open Erdos1052.CoreBounds Erdos1052.Core625

def splits : List ℕ → List (ℕ × List ℕ)
  | [] => [(1,[])]
  | p::ps =>
    let xs := splits ps
    xs.map (fun v => (v.1,p::v.2)) ++ xs.map (fun v => (p*v.1,v.2))

theorem split_dvd {d : ℕ} (pool : List ℕ) (pr : ∀ p∈pool,p.Prime) (dvd : d∣pool.prod) :
    ∃ rest : List ℕ, (d,rest)∈splits pool ∧ pool.prod=d*rest.prod ∧ ∀ p∈rest,p.Prime := by
  induction pool generalizing d with
  | nil =>
    have eq := Nat.eq_one_of_dvd_one dvd
    simp [eq,splits]
  | cons p ps ih =>
    have pp := pr p (by simp)
    have pspr : ∀ q∈ps,q.Prime := fun q qm => pr q (by simp [qm])
    change d∣p*ps.prod at dvd
    by_cases pd : p∣d
    · obtain ⟨k,rfl⟩ := pd
      obtain ⟨r,rm,rv,rp⟩ := ih pspr (Nat.dvd_of_mul_dvd_mul_left pp.pos dvd)
      refine ⟨r,List.mem_append_right _ (List.mem_map.mpr ⟨(k,r),rm,rfl⟩),?_,rp⟩
      simp only [List.prod_cons,rv,Nat.mul_assoc]
    · have cop := (pp.coprime_iff_not_dvd.mpr pd).symm
      obtain ⟨r,rm,rv,rp⟩ := ih pspr (cop.dvd_of_dvd_mul_left dvd)
      refine ⟨p::r,List.mem_append_left _ (List.mem_map.mpr ⟨(d,r),rm,rfl⟩),?_,?_⟩
      · simp only [List.prod_cons,rv]
        ac_rfl
      · intro q qm
        rcases List.mem_cons.mp qm with rfl|mem
        · exact pp
        · exact rp q mem

theorem first_step {T : Finset ℕ} {pool : List ℕ} {q : ℕ} (hp : primeSupport T)
    (pr : ∀ p∈pool,p.Prime) (qmem : q∈T) (least : ∀ t∈T,q≤t)
    (dv : demands T∣pool.prod*primesProduct T) :
    ∃ rest : List ℕ, (demand q,rest)∈splits pool ∧ (∀ p∈rest,p.Prime) ∧
      demands (T.erase q)∣(q::rest).prod*primesProduct (T.erase q) := by
  have qodd := (hp q qmem).1.odd_of_ne_two (hp q qmem).2
  have small := twice_oddPart_shift_le qodd
  change 2*demand q≤q+1 at small
  have pos : 0<demand q := Nat.ordCompl_pos 2 (by omega)
  have lt : demand q<q := by have := (hp q qmem).1.one_lt; omega
  have cop : (demand q).Coprime (primesProduct T) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p pm
    apply Nat.Coprime.symm
    apply (hp p pm).1.coprime_iff_not_dvd.mpr
    intro pd
    have le := Nat.le_of_dvd pos pd
    have := least p pm
    omega
  have part := (Finset.dvd_prod_of_mem demand qmem).trans dv
  have dd := cop.dvd_of_dvd_mul_right part
  obtain ⟨rest,sel,eq,primes⟩ := split_dvd pool pr dd
  refine ⟨rest,sel,primes,?_⟩
  change (∏ p∈T,demand p)∣pool.prod*∏ p∈T,p at dv
  rw [←Finset.mul_prod_erase T demand qmem,←Finset.mul_prod_erase T (fun p : ℕ => p) qmem,eq] at dv
  change demand q*demands (T.erase q)∣(demand q*rest.prod)*(q*primesProduct (T.erase q)) at dv
  apply Nat.dvd_of_mul_dvd_mul_left pos
  convert dv using 1 <;> simp only [List.prod_cons] <;> ac_rfl

end SquareGap

namespace SquareBuckets
structure Bucket where
  limit : ℕ
  product : ℕ
  entries : List ℕ

def table : List Bucket := [
  ⟨3, 3, [3]⟩,
  ⟨7, 35, [5, 7]⟩,
  ⟨13, 143, [11, 13]⟩,
  ⟨31, 6678671, [17, 19, 23, 29, 31]⟩,
  ⟨61, 584803025179, [37, 41, 43, 47, 53, 59, 61]⟩,
  ⟨127, 34227405074603836560875299, [67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]⟩,
  ⟨251, 40224164087605123167965131950664097119391, [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 197, 211, 223, 229, 233, 241, 251]⟩,
  ⟨457, 570556347720075293341918098668101, [257, 277, 281, 283, 307, 311, 313, 317, 349, 397, 401, 419, 457]⟩,
  ⟨967, 40842229879850226059514519529, [541, 569, 619, 659, 673, 761, 797, 887, 929, 967]⟩,
  ⟨1571, 26880935826382999042683713766629, [1171, 1249, 1259, 1307, 1381, 1447, 1483, 1531, 1567, 1571]⟩,
  ⟨3539, 187472041469686399, [2357, 2647, 2731, 3109, 3539]⟩,
  ⟨7417, 36617729, [4937, 7417]⟩,
  ⟨14923, 1232994683863, [8941, 9241, 14923]⟩,
  ⟨23039, 172105140125794619, [16699, 20897, 21407, 23039]⟩,
  ⟨33773, 1134806573, [33601, 33773]⟩,
  ⟨88093, 88093, [88093]⟩]

def valid (b : Bucket) : Bool := decide (b.entries.prod=b.product) &&
  b.entries.all (fun n => decide (0<n ∧ n≤b.limit))

theorem table_valid : ∀ b∈table,valid b=true := by decide +kernel

def screen (q : ℕ) : Bool :=
  table.all (fun b => decide (q≤b.limit ∨ q.gcd b.product=1))

theorem hit_entry {q : ℕ} (qp : q.Prime) (L : List ℕ) (hit : q∣L.prod) :
    ∃ n∈L,q∣n := by
  induction L with
  | nil => exact False.elim (qp.not_dvd_one (by simpa using hit))
  | cons t ts ih =>
    rcases qp.dvd_mul.mp (by simpa using hit : q∣t*ts.prod) with h|h
    · exact ⟨t,by simp,h⟩
    · obtain ⟨n,mem,d⟩ := ih h
      exact ⟨n,by simp [mem],d⟩

theorem screen_prime {q : ℕ} (qp : q.Prime) : screen q=true := by
  apply List.all_eq_true.mpr
  intro b mem
  obtain ⟨product,entries⟩ := Bool.and_eq_true_iff.mp (table_valid b mem)
  have eq := of_decide_eq_true product
  apply decide_eq_true
  by_cases le : q≤b.limit
  · exact Or.inl le
  right
  apply qp.coprime_iff_not_dvd.mpr
  intro d
  rw [←eq] at d
  obtain ⟨n,nm,dn⟩ := hit_entry qp b.entries d
  obtain ⟨pos,upper⟩ := of_decide_eq_true (List.all_eq_true.mp entries n nm)
  exact le ((Nat.le_of_dvd pos dn).trans upper)

end SquareBuckets

namespace SquareGap
open Erdos1052.CoreBounds Erdos1052.Core625

structure State (blocked : List ℕ) (modulus : ℕ) (low high : ℚ)
    (prev : ℕ) (pool : List ℕ) (value : ℚ) (T : Finset ℕ) : Prop where
  positive : 0≤value
  primes : primeSupport T
  resources : ∀ p∈pool,p.Prime
  allowed : ∀ p∈T,prev<p ∧ p∉blocked ∧ (p%3=2 → p%modulus=1%modulus)
  compat : demands T∣pool.prod*primesProduct T
  lower : low≤value*abundancy T
  upper : value*abundancy T<high

def ceiling (prev count : ℕ) (low value : ℚ) : ℕ :=
  max (max 8 prev) (⌊(2*(count:ℚ)+4)*low/(low-value)⌋.toNat+1)

def children (blocked : List ℕ) (modulus prev x : ℕ) (pool : List ℕ) (value : ℚ)
    (follow : ℕ → List ℕ → ℚ → Bool) : Bool :=
  (splits pool).all fun pair =>
    (List.range ((x+1).log2+1)).all fun j =>
      let q := 2^j*pair.1-1
      if (0<j ∧ prev<q ∧ q≤x ∧ q∉blocked ∧ (q%3=2 → q%modulus=1%modulus)) ∧ SquareBuckets.screen q=true
      then follow q (q::pair.2) (value*gain q) else true

def tree (blocked : List ℕ) (modulus : ℕ) (low high : ℚ) :
    ℕ → ℕ → List ℕ → ℚ → Bool
  | 0,_,_,_ => false
  | fuel+1,prev,pool,value =>
    if high≤value then true else if low≤value then false else
    let x := ceiling prev pool.length low value
    let s := x.log2+1
    decide (3≤ s ∧ value*(1+2/(x:ℚ))^pool.length*mersenneBound s<low) &&
      children blocked modulus prev x pool value (tree blocked modulus low high fuel)

end SquareGap

namespace SquareGap
open Erdos1052.CoreBounds Erdos1052.Core625

variable {blocked : List ℕ} {modulus prev : ℕ} {low high value : ℚ}
  {pool : List ℕ} {T : Finset ℕ} (st : State blocked modulus low high prev pool value T)
include st

theorem next_below {x s : ℕ} (hx : 1≤x) (hs : 3≤ s) (start : 2^(s-1)≤x+1)
    (price : value*(1+2/(x:ℚ))^pool.length*mersenneBound s<low) :
    ∃ q∈T,q≤x ∧ ∀ p∈T,q≤p := by
  have non : ∃ p∈T,p≤x := by
    by_contra! allBig
    have cap := suffix_bound T pool st.primes st.resources hx hs start allBig st.compat
    have bound := mul_le_mul_of_nonneg_left cap st.positive
    have := st.lower
    rw [←mul_assoc] at bound
    linarith
  obtain ⟨p,pm,pl⟩ := non
  have nt : T.Nonempty := ⟨p,pm⟩
  exact ⟨T.min' nt, T.min'_mem nt,(T.min'_le p pm).trans pl,fun t tm => T.min'_le t tm⟩

theorem follow_step {q : ℕ} (qm : q∈T) (least : ∀ p∈T,q≤p) :
    ∃ rest : List ℕ,(demand q,rest)∈splits pool ∧
      State blocked modulus low high q (q::rest) (value*gain q) (T.erase q) := by
  obtain ⟨rest,sel,rp,rem⟩ := first_step st.primes st.resources qm least st.compat
  refine ⟨rest,sel,?_⟩
  have rewriteValue : value*gain q*abundancy (T.erase q)=value*abundancy T := by
    rw [mul_assoc,Finset.mul_prod_erase T gain qm]
  constructor
  · exact mul_nonneg st.positive (zero_le_one.trans (gain_one_le q))
  · exact fun t tm => st.primes t (Finset.mem_of_mem_erase tm)
  · intro t tm
    rcases List.mem_cons.mp tm with rfl|tm
    · exact (st.primes _ qm).1
    · exact rp t tm
  · intro p pm
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp pm
    exact ⟨lt_of_le_of_ne (least p mem) ne.symm,(st.allowed p mem).2⟩
  · exact rem
  · rw [rewriteValue]; exact st.lower
  · rw [rewriteValue]; exact st.upper

theorem tree_sound {fuel : ℕ} (ok : tree blocked modulus low high fuel prev pool value=true) : False := by
  induction fuel generalizing prev pool value T with
  | zero => simp [tree] at ok
  | succ fuel ih =>
    by_cases above : high≤value
    · have one : 1≤abundancy T := Finset.one_le_prod (fun q _ => gain_one_le q)
      have prod := mul_le_mul_of_nonneg_left one st.positive
      have bound := st.upper
      linarith
    simp only [tree,if_neg above] at ok
    by_cases reached : low≤value
    · simp only [if_pos reached,Bool.false_eq_true] at ok
    rw [if_neg reached] at ok
    obtain ⟨price,can⟩ := Bool.and_eq_true_iff.mp ok
    let x := ceiling prev pool.length low value
    have pos : 1≤x := (by dsimp [x,ceiling]; omega)
    obtain ⟨hs,hprice⟩ := of_decide_eq_true price
    have start : 2^((x.log2+1)-1)≤x+1 := by
      simp only [Nat.add_sub_cancel]
      exact (Nat.log2_self_le (by omega)).trans (by omega)
    obtain ⟨q,qm,qx,least⟩ := next_below st pos hs start hprice
    obtain ⟨r,sel,next⟩ := follow_step st qm least
    let j := (1+q).factorization 2
    have form : 2^j*demand q=1+q := Nat.ordProj_mul_ordCompl_eq_self _ _
    have qodd := (st.primes q qm).1.odd_of_ne_two (st.primes q qm).2
    have jpos : 0<j := Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+q≠0) |>.mp
      (by simpa [Nat.add_comm] using even_iff_two_dvd.mp qodd.add_one)
    have dpos : 0<demand q := Nat.ordCompl_pos 2 (by omega)
    have powle : 2^j≤x+1 := calc
      2^j ≤ 2^j*demand q := Nat.le_mul_of_pos_right _ dpos
      _ = 1+q := form
      _ ≤ x+1 := by omega
    have jmem : j∈List.range ((x+1).log2+1) := List.mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_log2 (by omega : x+1≠0)).mpr powle))
    have branch := List.all_eq_true.mp (List.all_eq_true.mp can _ sel) j jmem
    have eq : 2^j*demand q-1=q := by omega
    obtain ⟨lowq,bq,rq⟩ := st.allowed q qm
    have eligibility : (0<j ∧ prev<q ∧ q≤x ∧ q∉blocked ∧ (q%3=2 → q%modulus=1%modulus)) ∧ SquareBuckets.screen q=true :=
      ⟨⟨jpos,lowq,qx,bq,rq⟩,SquareBuckets.screen_prime (st.primes q qm).1⟩
    simp only [eq] at branch
    change (if (0<j ∧ prev<q ∧ q≤x ∧ q∉blocked ∧ (q%3=2 → q%modulus=1%modulus)) ∧ SquareBuckets.screen q=true then _ else _) = true at branch
    rw [if_pos eligibility] at branch
    exact ih next branch

end SquareGap

namespace SquareGap
open Erdos1052.CoreBounds Erdos1052.Core625 Erdos1052.OddExponent

theorem initial_state {z a B modulus : ℕ} {S : Finset ℕ} {fixed pool : List ℕ} {H : ℚ}
    (h : SmallSquare.Balance z 2 a S) (zl : 5≤z) (large : 49≤a)
    (seed : B∣2^a+1) (sub : fixed.toFinset⊆S)
    (res : ∀ p∈pool,p.Prime) (restr : ∀ p∈S,p%3=2 → p%modulus=1%modulus)
    (ledger : pool.prod*(B*oddPart (1+z^2)*demands fixed.toFinset)=z^2*primesProduct fixed.toFinset)
    (price : H*((z:ℚ)^2+1)*abundancy fixed.toFinset=2*(z:ℚ)^2)
    (hh : 0<H ∧ H≤2) :
    State (z::fixed) modulus (H-1/2^48) H 1 pool 1 (S\fixed.toFinset) := by
  let F := fixed.toFinset
  let R := S\F
  have od := h.prime.odd_of_ne_two (by omega)
  have co : Odd (z^2) := od.pow
  have sigma : sigmaU (z^2)=1+z^2 := by
    simp [sigmaU,Nat.primeFactors_prime_pow (by decide : (2:ℕ)≠0) h.prime,
      h.prime.factorization_pow]
  have raw : (2^a+1)*(1+z^2)*shifted S=2*(2^a*z^2)*primesProduct S := by
    simpa only [shifted,primesProduct,Nat.add_comm 1,pow_succ',Nat.mul_assoc] using h.eqn
  have eqn : sigmaU (2^a*z^2)*shifted S=2*(2^a*z^2)*primesProduct S := by
    rwa [sigma_power_two_times (by omega) co co.pos.ne',sigma]
  obtain ⟨hs,_,_,oddEq⟩ := normalize (by omega) co co.pos.ne'
    (fun p ps => ⟨(h.simple p ps).1,h.outside p ps⟩) eqn
  rw [sigma] at oddEq
  have dsplit : demands R*demands F=demands S := Finset.prod_sdiff sub
  have psplit : primesProduct R*primesProduct F=primesProduct S := Finset.prod_sdiff sub
  have bsplit : abundancy R*abundancy F=abundancy S := Finset.prod_sdiff sub
  have sourcePos : 0<B*oddPart (1+z^2)*demands F := by
    have bp := Nat.pos_of_dvd_of_pos seed (by positivity)
    have op : 0<oddPart (1+z^2) := Nat.ordCompl_pos _ (by positivity)
    have dp : 0<demands F := Finset.prod_pos fun p _ => Nat.ordCompl_pos 2 (by positivity)
    positivity
  obtain ⟨m,hm⟩ := seed
  have compat : demands R∣pool.prod*primesProduct R := by
    refine ⟨m,?_⟩
    apply Nat.eq_of_mul_eq_mul_left sourcePos
    calc
      _ = (pool.prod*(B*oddPart (1+z^2)*demands F))*primesProduct R := by ac_rfl
      _ = z^2*primesProduct S := by rw [ledger,←psplit]; dsimp only [F]; ac_rfl
      _ = _ := by rw [←oddEq,hm,←dsplit]; ac_rfl
  have sp : (primesProduct S:ℚ)≠0 := by exact_mod_cast (Finset.prod_pos fun q hq => (hs q hq).1.pos).ne'
  have rat : ((2:ℚ)^a+1)*(1+(z:ℚ)^2)*(shifted S:ℚ)=2*(2^a*(z:ℚ)^2)*(primesProduct S:ℚ) := by
    exact_mod_cast raw
  rw [←abundancy_cross hs,←mul_assoc] at rat
  have ratio := mul_right_cancel₀ sp rat
  rw [←bsplit] at ratio
  have fp : 0<abundancy F := Finset.prod_pos fun q _ => lt_of_lt_of_le (by norm_num) (gain_one_le q)
  have factor : ((z:ℚ)^2+1)*abundancy F≠0 := by positivity
  have resEq : ((2:ℚ)^a+1)*abundancy R=2^a*H := by
    apply mul_left_cancel₀ factor
    linear_combination ratio-(2:ℚ)^a*price
  have powpos : 0<(2:ℚ)^a+1 := by positivity
  have powlo : (2:ℚ)^49≤2^a := pow_le_pow_right₀ (by norm_num) large
  have lower : H-1/2^48≤abundancy R := by
    apply le_of_mul_le_mul_left (a:=((2:ℚ)^a+1)) _ powpos
    rw [resEq]
    obtain ⟨_,cap⟩ := hh
    linarith
  have upper : abundancy R<H := by
    apply lt_of_mul_lt_mul_left (a:=((2:ℚ)^a+1)) _ powpos.le
    rw [resEq]
    linarith [hh.1]
  refine ⟨by norm_num,fun p pm => hs p (Finset.mem_sdiff.mp pm).1,res,?_,compat,?_,?_⟩
  · intro p pm
    obtain ⟨ps,pf⟩ := Finset.mem_sdiff.mp pm
    refine ⟨(hs p ps).1.one_lt,?_,restr p ps⟩
    simp only [List.mem_cons,not_or]
    exact ⟨fun pz => (h.outside p ps) (by rw [pz]; exact dvd_mul_of_dvd_right (dvd_pow_self z (by decide : 2≠0)) _),
      fun mem => pf (List.mem_toFinset.mpr mem)⟩
  · simpa using lower
  · simpa using upper

end SquareGap

namespace SquareGap
open BalanceFactors

theorem seed_at {a d k : ℕ} (form : a=d*k) (od : Odd k) : 2^d+1∣2^a+1 := by
  rw [form,pow_mul]
  simpa only [one_pow] using od.nat_add_dvd_pow_add_pow (2^d) 1

theorem strong_residue {a q : ℕ} (qp : q.Prime) (q2 : q≠2) (hi : 64∣a)
    (hit : q∣2^a+1) : q%128=1 := by
  letI : Fact q.Prime := ⟨qp⟩
  obtain ⟨k,form⟩ := hi
  let x := (2:ZMod q)^k
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at zero
  rw [form,Nat.mul_comm 64 k,pow_mul] at zero
  have power : x^(2^6) = -1 := eq_neg_of_add_eq_zero_left zero
  have minus : (-1:ZMod q)≠1 := by
    intro eq
    have two : (2:ZMod q)=0 := by linear_combination -eq
    have d : q∣2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using two)
    exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp d)
  have ord : orderOf x=2^(6+1) := orderOf_eq_prime_pow (p:=2) (n:=6)
    (by rw [power]; exact minus) (by rw [pow_succ,pow_mul,power]; ring)
  have nz : x≠0 := by
    intro eq
    rw [eq,zero_pow (by decide : 2^6≠0)] at power
    exact one_ne_zero (neg_eq_zero.mp power.symm)
  have div := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at div
  change 128∣q-1 at div
  have := qp.two_le
  omega

theorem high_filter {z a : ℕ} {S : Finset ℕ} (h : SmallSquare.Balance z 2 a S)
    (roots : z=5 ∨ z=11 ∨ z=181) (ap : 0<a) (hi : 64∣a) :
    ∀ p∈S,p%3=2 → p%128=1%128 := by
  intro p ps pm
  have form : a=2*(a/2) := by omega
  have bm : (2^a+1)%3=2 := by
    rw [form,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨q,qp,hit,qm⟩ := exists_prime_mod3 _ bm
  have q2 : q≠2 := fun eq => (by decide : ¬2∣1)
    ((Nat.dvd_add_right (dvd_pow_self 2 ap.ne')).mp (eq ▸ hit))
  have qr := strong_residue qp q2 hi hit
  have qz : q≠z := by omega
  have three : 3∉({z}:Finset ℕ) := by simpa using (show 3≠z by omega)
  have data := facts h.simple (SmallSquare.support h) h.eqn
  have qs := data.2.1 q qp q2 (by simpa using qz) hit
  have same := data.2.2.1 3 Nat.prime_three (by decide) three q qs p ps (by omega) (by omega)
  simpa [←same] using qr

end SquareGap

namespace SquareGap
open Erdos1052.CoreBounds Erdos1052.Core625
structure Checkpoint where
  previous : ℕ
  pool : List ℕ
  value : ℚ
  deriving DecidableEq

def Closed (blocked : List ℕ) (modulus : ℕ) (low high : ℚ) (k : Checkpoint) : Prop :=
  ∀ T : Finset ℕ,State blocked modulus low high k.previous k.pool k.value T → False

def cutTree (done : List Checkpoint) (blocked : List ℕ) (modulus : ℕ) (low high : ℚ) :
    ℕ → ℕ → List ℕ → ℚ → Bool
  | 0,_,_,_ => false
  | fuel+1,prev,pool,value =>
    if (⟨prev,pool,value⟩:Checkpoint)∈done then true else if high≤value then true else if low≤value then false else
    let x := ceiling prev pool.length low value
    let s := x.log2+1
    decide (3≤ s ∧ value*(1+2/(x:ℚ))^pool.length*mersenneBound s<low) &&
      children blocked modulus prev x pool value (cutTree done blocked modulus low high fuel)

variable {blocked : List ℕ} {modulus prev : ℕ} {low high value : ℚ}
  {pool : List ℕ} {T : Finset ℕ} (st : State blocked modulus low high prev pool value T)
include st
theorem cut_sound {done : List Checkpoint} (known : ∀ k∈done, Closed blocked modulus low high k) {fuel : ℕ} (ok : cutTree done blocked modulus low high fuel prev pool value=true) : False := by
  induction fuel generalizing prev pool value T with
  | zero => simp [cutTree] at ok
  | succ fuel ih =>
    by_cases cached : (⟨prev,pool,value⟩:Checkpoint)∈done
    · exact known _ cached _ st
    simp only [cutTree,if_neg cached] at ok
    by_cases above : high≤value
    · have one : 1≤abundancy T := Finset.one_le_prod (fun q _ => gain_one_le q)
      have prod := mul_le_mul_of_nonneg_left one st.positive
      have bound := st.upper
      linarith
    simp only [if_neg above] at ok
    by_cases reached : low≤value
    · simp only [if_pos reached,Bool.false_eq_true] at ok
    rw [if_neg reached] at ok
    obtain ⟨price,can⟩ := Bool.and_eq_true_iff.mp ok
    let x := ceiling prev pool.length low value
    have pos : 1≤x := (by dsimp [x,ceiling]; omega)
    obtain ⟨hs,hprice⟩ := of_decide_eq_true price
    have start : 2^((x.log2+1)-1)≤x+1 := by
      simp only [Nat.add_sub_cancel]
      exact (Nat.log2_self_le (by omega)).trans (by omega)
    obtain ⟨q,qm,qx,least⟩ := next_below st pos hs start hprice
    obtain ⟨r,sel,next⟩ := follow_step st qm least
    let j := (1+q).factorization 2
    have form : 2^j*demand q=1+q := Nat.ordProj_mul_ordCompl_eq_self _ _
    have qodd := (st.primes q qm).1.odd_of_ne_two (st.primes q qm).2
    have jpos : 0<j := Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+q≠0) |>.mp
      (by simpa [Nat.add_comm] using even_iff_two_dvd.mp qodd.add_one)
    have dpos : 0<demand q := Nat.ordCompl_pos 2 (by omega)
    have powle : 2^j≤x+1 := calc
      2^j ≤ 2^j*demand q := Nat.le_mul_of_pos_right _ dpos
      _ = 1+q := form
      _ ≤ x+1 := by omega
    have jmem : j∈List.range ((x+1).log2+1) := List.mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_log2 (by omega : x+1≠0)).mpr powle))
    have branch := List.all_eq_true.mp (List.all_eq_true.mp can _ sel) j jmem
    have eq : 2^j*demand q-1=q := by omega
    obtain ⟨lowq,bq,rq⟩ := st.allowed q qm
    have eligibility : (0<j ∧ prev<q ∧ q≤x ∧ q∉blocked ∧ (q%3=2 → q%modulus=1%modulus)) ∧ SquareBuckets.screen q=true :=
      ⟨⟨jpos,lowq,qx,bq,rq⟩,SquareBuckets.screen_prime (st.primes q qm).1⟩
    simp only [eq] at branch
    change (if (0<j ∧ prev<q ∧ q≤x ∧ q∉blocked ∧ (q%3=2 → q%modulus=1%modulus)) ∧ SquareBuckets.screen q=true then _ else _) = true at branch
    rw [if_pos eligibility] at branch
    exact ih next branch

end SquareGap

namespace SquareGap
namespace Cut5Odd
private abbrev Done := Closed [5, 3, 7, 13] 1 (329853488332799/281474976710656:ℚ) (75/64:ℚ)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c0 : Done ⟨22921,[22921, 61],(1638400/1398181:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=28)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c1 : Done ⟨79,[79, 73, 61],(409600/351787:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨22921,[22921, 61],(1638400/1398181:ℚ)⟩]) (fuel:=28)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c0
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c2 : Done ⟨1048447,[1048447, 131071, 37591, 15583, 2503],(236118324143482260684800/201487864298414872069183:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=28)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c3 : Done ⟨131071,[131071, 37591, 15583, 8191, 2503],(1844674407370955161600/1574125441217644971199:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨1048447,[1048447, 131071, 37591, 15583, 2503],(236118324143482260684800/201487864298414872069183:ℚ)⟩]) (fuel:=28)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c2
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c4 : Done ⟨262111,[262111, 37591, 15583, 2503],(450359962737049600/384309434898039649:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=28)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c5 : Done ⟨131071,[131071, 15583, 8191, 2503, 127, 37],(230584300921369395200/196770914534907656611:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=28)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c6 : Done ⟨15583,[15583, 8191, 2503, 127, 37],(1759218604441600/1501254392923741:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨131071,[131071, 37591, 15583, 8191, 2503],(1844674407370955161600/1574125441217644971199:ℚ)⟩, ⟨262111,[262111, 37591, 15583, 2503],(450359962737049600/384309434898039649:ℚ)⟩, ⟨131071,[131071, 15583, 8191, 2503, 127, 37],(230584300921369395200/196770914534907656611:ℚ)⟩]) (fuel:=28)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl
    · exact c3
    · exact c4
    · exact c5
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c7 : Done ⟨1153183,[1153183, 1048573, 131071, 16381, 2503, 127],(967140655691703339764940800/825293635604469555442261729:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=28)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c8 : Done ⟨36037,[36037, 16381, 2503, 127],(219902325555200/187652178516457:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨1153183,[1153183, 1048573, 131071, 16381, 2503, 127],(967140655691703339764940800/825293635604469555442261729:ℚ)⟩]) (fuel:=28)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c7
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c9 : Done ⟨16381,[16381, 2503, 487, 127, 37],(109951162777600/93828692862559:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨36037,[36037, 16381, 2503, 127],(219902325555200/187652178516457:ℚ)⟩]) (fuel:=28)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c8
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c10 : Done ⟨1048447,[1048447, 131071, 72073, 20023, 127],(29514790517935282585600/25185963071834683704721:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=28)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c11 : Done ⟨160183,[160183, 72073, 8191, 127],(14073748835532800/12009631164785263:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=28)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c12 : Done ⟨524287,[524287, 524221, 72073, 20023, 127],(59029581035870565171200/50371974153353049029491:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=28)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c13 : Done ⟨72073,[72073, 20023, 8191, 127],(1759218604441600/1501213267403503:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨1048447,[1048447, 131071, 72073, 20023, 127],(29514790517935282585600/25185963071834683704721:ℚ)⟩, ⟨160183,[160183, 72073, 8191, 127],(14073748835532800/12009631164785263:ℚ)⟩, ⟨524287,[524287, 524221, 72073, 20023, 127],(59029581035870565171200/50371974153353049029491:ℚ)⟩]) (fuel:=28)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl
    · exact c10
    · exact c11
    · exact c12
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c14 : Done ⟨524287,[524287, 524221, 160183, 131071, 36037, 127],(30948500982134506872478105600/26409421649912807918075189689:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=28)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c15 : Done ⟨524287,[524287, 262111, 160183, 131071, 36037, 127],(15474250491067253436239052800/13204736014162530681171883699:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=28)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c16 : Done ⟨1048447,[1048447, 524287, 160183, 131071, 36037, 127],(61897001964269013744956211200/52819095191886883057493267923:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=28)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c17 : Done ⟨160183,[160183, 131071, 36037, 8191, 127],(922337203685477580800/787068103477602923437:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨524287,[524287, 524221, 160183, 131071, 36037, 127],(30948500982134506872478105600/26409421649912807918075189689:ℚ)⟩, ⟨524287,[524287, 262111, 160183, 131071, 36037, 127],(15474250491067253436239052800/13204736014162530681171883699:ℚ)⟩, ⟨1048447,[1048447, 524287, 160183, 131071, 36037, 127],(61897001964269013744956211200/52819095191886883057493267923:ℚ)⟩]) (fuel:=28)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl
    · exact c14
    · exact c15
    · exact c16
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c18 : Done ⟨131071,[131071, 36037, 20023, 8191, 127],(115292150460684697600/98384127129171281197:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨160183,[160183, 131071, 36037, 8191, 127],(922337203685477580800/787068103477602923437:ℚ)⟩]) (fuel:=28)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c17
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c19 : Done ⟨262111,[262111, 160183, 36037, 127],(225179981368524800/192156031630980787:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=28)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c20 : Done ⟨1048447,[1048447, 524287, 131071, 75181, 20023, 487],(61897001964269013744956211200/52818782969102642765350626739:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=28)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c21 : Done ⟨1048573,[1048573, 131071, 75181, 20023, 8191, 487],(967140655691703339764940800/825293483986816216546493593:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=28)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c22 : Done ⟨16777183,[16777183, 4194271, 2562943, 2405791, 8191, 487],(2028240960365167042394725128601600/1730765620588654688834420446544953:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=28)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c23 : Done ⟨2562943,[2562943, 2405791, 524287, 131071, 8191, 487],(1980704062856608439838598758400/1690201305078592651414600999417:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨16777183,[16777183, 4194271, 2562943, 2405791, 8191, 487],(2028240960365167042394725128601600/1730765620588654688834420446544953:ℚ)⟩]) (fuel:=28)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c22
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c24 : Done ⟨9623161,[9623161, 4194271, 524287, 20023, 8191, 487],(1980704062856608439838598758400/1690201034660129343585358921927:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=28)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c25 : Done ⟨4194271,[4194271, 2405791, 524287, 20023, 8191, 487],(495176015714152109959649689600/422550390394177883299839234337:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨9623161,[9623161, 4194271, 524287, 20023, 8191, 487],(1980704062856608439838598758400/1690201034660129343585358921927:ℚ)⟩]) (fuel:=28)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c24
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c26 : Done ⟨524287,[524287, 131071, 75181, 20023, 8191, 487],(483570327845851669882470400/412647135525133599400815667:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨1048447,[1048447, 524287, 131071, 75181, 20023, 487],(61897001964269013744956211200/52818782969102642765350626739:ℚ)⟩, ⟨1048573,[1048573, 131071, 75181, 20023, 8191, 487],(967140655691703339764940800/825293483986816216546493593:ℚ)⟩, ⟨2562943,[2562943, 2405791, 524287, 131071, 8191, 487],(1980704062856608439838598758400/1690201305078592651414600999417:ℚ)⟩, ⟨4194271,[4194271, 2405791, 524287, 20023, 8191, 487],(495176015714152109959649689600/422550390394177883299839234337:ℚ)⟩]) (fuel:=28)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl
    · exact c20
    · exact c21
    · exact c23
    · exact c25
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c27 : Done ⟨2096893,[2096893, 131071, 75181, 20023, 487],(236118324143482260684800/201487955185024285501543:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=28)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c28 : Done ⟨1048447,[1048447, 131071, 75181, 20023, 487],(118059162071741130342400/100744025636917647710797:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨2096893,[2096893, 131071, 75181, 20023, 487],(236118324143482260684800/201487955185024285501543:ℚ)⟩]) (fuel:=28)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c27
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c29 : Done ⟨1048573,[1048573, 1048447, 160183, 75181, 487],(7555786372591432341913600/6447608134120854155709031:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=28)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c30 : Done ⟨1281463,[1281463, 1048447, 524287, 75181, 487],(30223145490365729367654400/25790437006451126156135629:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=28)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c31 : Done ⟨524287,[524287, 160183, 75181, 8191, 487],(29514790517935282585600/25186017315380579095117:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨1048573,[1048573, 1048447, 160183, 75181, 487],(7555786372591432341913600/6447608134120854155709031:ℚ)⟩, ⟨1281463,[1281463, 1048447, 524287, 75181, 487],(30223145490365729367654400/25790437006451126156135629:ℚ)⟩]) (fuel:=28)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact c29
    · exact c30
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c32 : Done ⟨160183,[160183, 75181, 8191, 487],(56294995342131200/48038607318855091:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨524287,[524287, 160183, 75181, 8191, 487],(29514790517935282585600/25186017315380579095117:ℚ)⟩]) (fuel:=28)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c31
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c33 : Done ⟨524221,[524221, 75181, 20023, 487],(450359962737049600/384309058422010201:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=28)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c34 : Done ⟨75181,[75181, 20023, 8191, 487],(7036874417766400/6004863402142771:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨524287,[524287, 131071, 75181, 20023, 8191, 487],(483570327845851669882470400/412647135525133599400815667:ℚ)⟩, ⟨1048447,[1048447, 131071, 75181, 20023, 487],(118059162071741130342400/100744025636917647710797:ℚ)⟩, ⟨160183,[160183, 75181, 8191, 487],(56294995342131200/48038607318855091:ℚ)⟩, ⟨524221,[524221, 75181, 20023, 487],(450359962737049600/384309058422010201:ℚ)⟩]) (fuel:=28)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl
    · exact c26
    · exact c28
    · exact c32
    · exact c33
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c35 : Done ⟨524287,[524287, 524221, 160183, 131071, 37591, 487],(123794003928538027489912422400/105637807778224401585586792987:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=28)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c36 : Done ⟨160183,[160183, 131071, 37591, 8191, 487],(3689348814741910323200/3148276025340871295671:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨524287,[524287, 524221, 160183, 131071, 37591, 487],(123794003928538027489912422400/105637807778224401585586792987:ℚ)⟩]) (fuel:=28)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c35
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c37 : Done ⟨37591,[37591, 20023, 8191, 487],(3518437208883200/3002471637115081:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨75181,[75181, 20023, 8191, 487],(7036874417766400/6004863402142771:ℚ)⟩, ⟨160183,[160183, 131071, 37591, 8191, 487],(3689348814741910323200/3148276025340871295671:ℚ)⟩]) (fuel:=28)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact c34
    · exact c36
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c38 : Done ⟨20023,[20023, 8191, 487, 127, 37],(439804651110400/375318938650309:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨72073,[72073, 20023, 8191, 127],(1759218604441600/1501213267403503:ℚ)⟩, ⟨131071,[131071, 36037, 20023, 8191, 127],(115292150460684697600/98384127129171281197:ℚ)⟩, ⟨262111,[262111, 160183, 36037, 127],(225179981368524800/192156031630980787:ℚ)⟩, ⟨37591,[37591, 20023, 8191, 487],(3518437208883200/3002471637115081:ℚ)⟩]) (fuel:=28)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl
    · exact c13
    · exact c18
    · exact c19
    · exact c37
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c39 : Done ⟨20023,[20023, 15583, 9397],(3435973836800/2932036989373:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=28)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c40 : Done ⟨20023,[20023, 18793, 487],(214748364800/183254320393:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=28)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c41 : Done ⟨2503,[2503, 487, 127, 37],(6710886400/5727897739:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨15583,[15583, 8191, 2503, 127, 37],(1759218604441600/1501254392923741:ℚ)⟩, ⟨16381,[16381, 2503, 487, 127, 37],(109951162777600/93828692862559:ℚ)⟩, ⟨20023,[20023, 8191, 487, 127, 37],(439804651110400/375318938650309:ℚ)⟩, ⟨20023,[20023, 15583, 9397],(3435973836800/2932036989373:ℚ)⟩, ⟨20023,[20023, 18793, 487],(214748364800/183254320393:ℚ)⟩]) (fuel:=28)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl
    · exact c6
    · exact c9
    · exact c38
    · exact c39
    · exact c40
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c42 : Done ⟨8191,[8191, 487, 313, 127, 37],(6871947673600/5866994346379:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=28)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c43 : Done ⟨127,[127, 79, 61, 37],(26214400/22644481:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨2503,[2503, 487, 127, 37],(6710886400/5727897739:ℚ)⟩, ⟨8191,[8191, 487, 313, 127, 37],(6871947673600/5866994346379:ℚ)⟩]) (fuel:=28)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact c41
    · exact c42
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c44 : Done ⟨37,[37, 31, 5],(1280/1147:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨79,[79, 73, 61],(409600/351787:ℚ)⟩, ⟨127,[127, 79, 61, 37],(26214400/22644481:ℚ)⟩]) (fuel:=28)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact c1
    · exact c43
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c45 : Done ⟨31,[31, 19, 5],(640/589:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨37,[37, 31, 5],(1280/1147:ℚ)⟩]) (fuel:=28)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c44
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c46 : Done ⟨1,[5, 5],1⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨31,[31, 19, 5],(640/589:ℚ)⟩]) (fuel:=28)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c45
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checked : Done ⟨1,[5, 5],1⟩ := c46
end Cut5Odd
end SquareGap

namespace SquareGap
namespace Cut5Twice
private abbrev Done := Closed [5, 7, 13] 1 (439804651110399/281474976710656:ℚ) (25/16:ℚ)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c0 : Done ⟨524287,[524287, 131071, 13759, 1951],(2882303761517117440/1844674915749304993:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=24)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c1 : Done ⟨81919,[81919, 15607, 43],(85899345920/54975922819:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=24)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c2 : Done ⟨15607,[15607, 43, 5],(1048576/671101:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨81919,[81919, 15607, 43],(85899345920/54975922819:ℚ)⟩]) (fuel:=24)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c1
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c3 : Done ⟨1951,[1951, 43, 5],(131072/83893:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨524287,[524287, 131071, 13759, 1951],(2882303761517117440/1844674915749304993:ℚ)⟩, ⟨15607,[15607, 43, 5],(1048576/671101:ℚ)⟩]) (fuel:=24)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact c0
    · exact c2
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c4 : Done ⟨8191,[8191, 5503, 5119, 61],(21990232555520/14075097219907:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=24)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c5 : Done ⟨61,[61, 43, 5],(4096/2623:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨1951,[1951, 43, 5],(131072/83893:ℚ)⟩, ⟨8191,[8191, 5503, 5119, 61],(21990232555520/14075097219907:ℚ)⟩]) (fuel:=24)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact c3
    · exact c4
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c6 : Done ⟨43,[43, 31, 5],(2048/1333:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨61,[61, 43, 5],(4096/2623:ℚ)⟩]) (fuel:=24)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c5
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c7 : Done ⟨127,[127, 79, 61, 11],(10485760/6732143:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=24)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c8 : Done ⟨313,[313, 61, 11],(327680/210023:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=24)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c9 : Done ⟨61,[61, 11, 5],(1024/671:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨127,[127, 79, 61, 11],(10485760/6732143:ℚ)⟩, ⟨313,[313, 61, 11],(327680/210023:ℚ)⟩]) (fuel:=24)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact c7
    · exact c8
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c10 : Done ⟨11,[11, 5],(16/11:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨43,[43, 31, 5],(2048/1333:ℚ)⟩, ⟨61,[61, 11, 5],(1024/671:ℚ)⟩]) (fuel:=24)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact c6
    · exact c9
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c11 : Done ⟨37,[37, 31, 23],(40960/26381:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=24)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c12 : Done ⟨16381,[16381, 15583, 151, 127, 23],(175921860444160/112590043066733:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=24)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c13 : Done ⟨8191,[8191, 487, 151, 127, 23],(2748779069440/1759439717207:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨16381,[16381, 15583, 151, 127, 23],(175921860444160/112590043066733:ℚ)⟩]) (fuel:=24)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c12
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c14 : Done ⟨487,[487, 151, 127, 23],(335544320/214801577:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨8191,[8191, 487, 151, 127, 23],(2748779069440/1759439717207:ℚ)⟩]) (fuel:=24)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c13
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c15 : Done ⟨1471,[1471, 151, 127, 61],(2684354560/1720771387:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=24)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c16 : Done ⟨367,[367, 127, 61, 19],(83886080/54019831:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=24)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c17 : Done ⟨127,[127, 61, 23, 19],(5242880/3385439:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨487,[487, 151, 127, 23],(335544320/214801577:ℚ)⟩, ⟨1471,[1471, 151, 127, 61],(2684354560/1720771387:ℚ)⟩, ⟨367,[367, 127, 61, 19],(83886080/54019831:ℚ)⟩]) (fuel:=24)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl
    · exact c14
    · exact c15
    · exact c16
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c18 : Done ⟨61,[61, 23, 19],(40960/26657:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨127,[127, 61, 23, 19],(5242880/3385439:ℚ)⟩]) (fuel:=24)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c17
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c19 : Done ⟨23,[23, 19],(640/437:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨37,[37, 31, 23],(40960/26381:ℚ)⟩, ⟨61,[61, 23, 19],(40960/26657:ℚ)⟩]) (fuel:=24)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact c11
    · exact c18
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c20 : Done ⟨1048447,[1048447, 524287, 15583, 6007, 127, 37],(377789318629571617095680/241785202601203616383891:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=24)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c21 : Done ⟨524287,[524287, 15583, 8191, 6007, 127, 37],(2951479051793528258560/1888948696983689992723:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨1048447,[1048447, 524287, 15583, 6007, 127, 37],(377789318629571617095680/241785202601203616383891:ℚ)⟩]) (fuel:=24)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c20
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c22 : Done ⟨15583,[15583, 8191, 6007, 127, 37],(5629499534213120/3602890586613229:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨524287,[524287, 15583, 8191, 6007, 127, 37],(2951479051793528258560/1888948696983689992723:ℚ)⟩]) (fuel:=24)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c21
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c23 : Done ⟨36037,[36037, 8191, 6007, 127],(351843720888320/225188863244563:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=24)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c24 : Done ⟨8191,[8191, 6007, 487, 127, 37],(175921860444160/112597556034181:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨15583,[15583, 8191, 6007, 127, 37],(5629499534213120/3602890586613229:ℚ)⟩, ⟨36037,[36037, 8191, 6007, 127],(351843720888320/225188863244563:ℚ)⟩]) (fuel:=24)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact c22
    · exact c23
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c25 : Done ⟨6007,[6007, 487, 127, 37],(21474836480/13746496891:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨8191,[8191, 6007, 487, 127, 37],(175921860444160/112597556034181:ℚ)⟩]) (fuel:=24)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c24
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c26 : Done ⟨16381,[16381, 15583, 9397, 751],(2814749767106560/1801443496984081:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=24)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c27 : Done ⟨524287,[524287, 131071, 18793, 15583, 8191, 751],(193428131138340667952988160/123794043761105281875914983:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=24)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c28 : Done ⟨1994623,[1994623, 1048447, 131071, 18793, 751],(6044629098073145873530880/3868565616944016294079993:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=24)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c29 : Done ⟨131071,[131071, 18793, 15583, 8191, 751],(368934881474191032320/236118850479041597209:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨524287,[524287, 131071, 18793, 15583, 8191, 751],(193428131138340667952988160/123794043761105281875914983:ℚ)⟩, ⟨1994623,[1994623, 1048447, 131071, 18793, 751],(6044629098073145873530880/3868565616944016294079993:ℚ)⟩]) (fuel:=24)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact c27
    · exact c28
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c30 : Done ⟨524287,[524287, 150343, 15583, 8191, 751],(11805916207174113034240/7555796193258492790423:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=24)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c31 : Done ⟨1048447,[1048447, 150343, 15583, 751],(2882303761517117440/1844678564004220393:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=24)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c32 : Done ⟨18793,[18793, 15583, 8191, 751],(2814749767106560/1801457610600679:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨131071,[131071, 18793, 15583, 8191, 751],(368934881474191032320/236118850479041597209:ℚ)⟩, ⟨524287,[524287, 150343, 15583, 8191, 751],(11805916207174113034240/7555796193258492790423:ℚ)⟩, ⟨1048447,[1048447, 150343, 15583, 751],(2882303761517117440/1844678564004220393:ℚ)⟩]) (fuel:=24)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl
    · exact c29
    · exact c30
    · exact c31
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c33 : Done ⟨18793,[18793, 16381, 751, 487],(175921860444160/112591452619021:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=24)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c34 : Done ⟨8191,[8191, 751, 487, 127, 37],(21990232555520/14077037553133:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨16381,[16381, 15583, 9397, 751],(2814749767106560/1801443496984081:ℚ)⟩, ⟨18793,[18793, 15583, 8191, 751],(2814749767106560/1801457610600679:ℚ)⟩, ⟨18793,[18793, 16381, 751, 487],(175921860444160/112591452619021:ℚ)⟩]) (fuel:=24)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl
    · exact c26
    · exact c32
    · exact c33
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c35 : Done ⟨61,[61, 47, 37],(163840/106079:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨6007,[6007, 487, 127, 37],(21474836480/13746496891:ℚ)⟩, ⟨8191,[8191, 751, 487, 127, 37],(21990232555520/14077037553133:ℚ)⟩]) (fuel:=24)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact c25
    · exact c34
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c36 : Done ⟨73,[73, 61, 3],(20480/13359:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=24)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c37 : Done ⟨37,[37, 31, 3],(5120/3441:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨61,[61, 47, 37],(163840/106079:ℚ)⟩, ⟨73,[73, 61, 3],(20480/13359:ℚ)⟩]) (fuel:=24)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact c35
    · exact c36
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c38 : Done ⟨31,[31, 19, 3],(2560/1767:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨37,[37, 31, 3],(5120/3441:ℚ)⟩]) (fuel:=24)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c37
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c39 : Done ⟨3,[3, 5],(4/3:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨11,[11, 5],(16/11:ℚ)⟩, ⟨23,[23, 19],(640/437:ℚ)⟩, ⟨31,[31, 19, 3],(2560/1767:ℚ)⟩]) (fuel:=24)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl
    · exact c10
    · exact c19
    · exact c38
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c40 : Done ⟨1,[5],1⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨3,[3, 5],(4/3:ℚ)⟩]) (fuel:=24)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c39
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checked : Done ⟨1,[5],1⟩ := c40
end Cut5Twice
end SquareGap

namespace SquareGap
namespace Cut5High
private abbrev Done := Closed [5, 7, 13] 128 (439804651110399/281474976710656:ℚ) (25/16:ℚ)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c0 : Done ⟨22921,[22921, 61, 3],(6553600/4194543:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c1 : Done ⟨79,[79, 73, 61, 3],(1638400/1055361:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨22921,[22921, 61, 3],(6553600/4194543:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c0
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c2 : Done ⟨1048447,[1048447, 131071, 37591, 15583, 2503, 3],(944473296573929042739200/604463592895244616207549:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c3 : Done ⟨131071,[131071, 37591, 15583, 8191, 2503, 3],(7378697629483820646400/4722376323652934913597:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨1048447,[1048447, 131071, 37591, 15583, 2503, 3],(944473296573929042739200/604463592895244616207549:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c2
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c4 : Done ⟨262111,[262111, 37591, 15583, 2503, 3],(1801439850948198400/1152928304694118947:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c5 : Done ⟨131071,[131071, 15583, 8191, 2503, 127, 37, 3],(922337203685477580800/590312743604722969833:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c6 : Done ⟨15583,[15583, 8191, 2503, 127, 37, 3],(7036874417766400/4503763178771223:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨131071,[131071, 37591, 15583, 8191, 2503, 3],(7378697629483820646400/4722376323652934913597:ℚ)⟩, ⟨262111,[262111, 37591, 15583, 2503, 3],(1801439850948198400/1152928304694118947:ℚ)⟩, ⟨131071,[131071, 15583, 8191, 2503, 127, 37, 3],(922337203685477580800/590312743604722969833:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl
    · exact c3
    · exact c4
    · exact c5
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c7 : Done ⟨1153183,[1153183, 1048573, 131071, 16381, 2503, 127, 3],(3868562622766813359059763200/2475880906813408666326785187:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c8 : Done ⟨36037,[36037, 16381, 2503, 127, 3],(879609302220800/562956535549371:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨1153183,[1153183, 1048573, 131071, 16381, 2503, 127, 3],(3868562622766813359059763200/2475880906813408666326785187:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c7
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c9 : Done ⟨16381,[16381, 2503, 487, 127, 37, 3],(439804651110400/281486078587677:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨36037,[36037, 16381, 2503, 127, 3],(879609302220800/562956535549371:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c8
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c10 : Done ⟨5085841,[5085841, 1048447, 131071, 72073, 3],(236118324143482260684800/151115748717977608750923:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c11 : Done ⟨1048447,[1048447, 131071, 72073, 20023, 127, 3],(118059162071741130342400/75557889215504051114163:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨5085841,[5085841, 1048447, 131071, 72073, 3],(236118324143482260684800/151115748717977608750923:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c10
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c12 : Done ⟨160183,[160183, 72073, 8191, 127, 3],(56294995342131200/36028893494355789:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c13 : Done ⟨524287,[524287, 524221, 72073, 20023, 127, 3],(236118324143482260684800/151115922460059147088473:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c14 : Done ⟨72073,[72073, 20023, 8191, 127, 3],(7036874417766400/4503639802210509:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨1048447,[1048447, 131071, 72073, 20023, 127, 3],(118059162071741130342400/75557889215504051114163:ℚ)⟩, ⟨160183,[160183, 72073, 8191, 127, 3],(56294995342131200/36028893494355789:ℚ)⟩, ⟨524287,[524287, 524221, 72073, 20023, 127, 3],(236118324143482260684800/151115922460059147088473:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl
    · exact c11
    · exact c12
    · exact c13
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c15 : Done ⟨524287,[524287, 524221, 160183, 131071, 36037, 127, 3],(123794003928538027489912422400/79228264949738423754225569067:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c16 : Done ⟨524287,[524287, 262111, 160183, 131071, 36037, 127, 3],(61897001964269013744956211200/39614208042487592043515651097:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c17 : Done ⟨1048447,[1048447, 524287, 160183, 131071, 36037, 127, 3],(247588007857076054979824844800/158457285575660649172479803769:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c18 : Done ⟨160183,[160183, 131071, 36037, 8191, 127, 3],(3689348814741910323200/2361204310432808770311:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨524287,[524287, 524221, 160183, 131071, 36037, 127, 3],(123794003928538027489912422400/79228264949738423754225569067:ℚ)⟩, ⟨524287,[524287, 262111, 160183, 131071, 36037, 127, 3],(61897001964269013744956211200/39614208042487592043515651097:ℚ)⟩, ⟨1048447,[1048447, 524287, 160183, 131071, 36037, 127, 3],(247588007857076054979824844800/158457285575660649172479803769:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl
    · exact c15
    · exact c16
    · exact c17
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c19 : Done ⟨131071,[131071, 36037, 20023, 8191, 127, 3],(461168601842738790400/295152381387513843591:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨160183,[160183, 131071, 36037, 8191, 127, 3],(3689348814741910323200/2361204310432808770311:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c18
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c20 : Done ⟨262111,[262111, 160183, 36037, 127, 3],(900719925474099200/576468094892942361:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c21 : Done ⟨36037,[36037, 20023, 8191, 127, 3],(3518437208883200/2251851144704121:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨72073,[72073, 20023, 8191, 127, 3],(7036874417766400/4503639802210509:ℚ)⟩, ⟨131071,[131071, 36037, 20023, 8191, 127, 3],(461168601842738790400/295152381387513843591:ℚ)⟩, ⟨262111,[262111, 160183, 36037, 127, 3],(900719925474099200/576468094892942361:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl
    · exact c14
    · exact c19
    · exact c20
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c22 : Done ⟨1048447,[1048447, 524287, 131071, 75181, 20023, 487, 3],(247588007857076054979824844800/158456348907307928296051880217:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c23 : Done ⟨1048573,[1048573, 131071, 75181, 20023, 8191, 487, 3],(3868562622766813359059763200/2475880451960448649639480779:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c24 : Done ⟨16777183,[16777183, 4194271, 2562943, 2405791, 8191, 487, 3],(8112963841460668169578900514406400/5192296861765964066503261339634859:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c25 : Done ⟨2562943,[2562943, 2405791, 524287, 131071, 8191, 487, 3],(7922816251426433759354395033600/5070603915235777954243802998251:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨16777183,[16777183, 4194271, 2562943, 2405791, 8191, 487, 3],(8112963841460668169578900514406400/5192296861765964066503261339634859:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c24
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c26 : Done ⟨9623161,[9623161, 4194271, 524287, 20023, 8191, 487, 3],(7922816251426433759354395033600/5070603103980388030756076765781:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c27 : Done ⟨4194271,[4194271, 2405791, 524287, 20023, 8191, 487, 3],(1980704062856608439838598758400/1267651171182533649899517703011:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨9623161,[9623161, 4194271, 524287, 20023, 8191, 487, 3],(7922816251426433759354395033600/5070603103980388030756076765781:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c26
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c28 : Done ⟨524287,[524287, 131071, 75181, 20023, 8191, 487, 3],(1934281311383406679529881600/1237941406575400798202447001:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨1048447,[1048447, 524287, 131071, 75181, 20023, 487, 3],(247588007857076054979824844800/158456348907307928296051880217:ℚ)⟩, ⟨1048573,[1048573, 131071, 75181, 20023, 8191, 487, 3],(3868562622766813359059763200/2475880451960448649639480779:ℚ)⟩, ⟨2562943,[2562943, 2405791, 524287, 131071, 8191, 487, 3],(7922816251426433759354395033600/5070603915235777954243802998251:ℚ)⟩, ⟨4194271,[4194271, 2405791, 524287, 20023, 8191, 487, 3],(1980704062856608439838598758400/1267651171182533649899517703011:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl
    · exact c22
    · exact c23
    · exact c25
    · exact c27
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c29 : Done ⟨2405791,[2405791, 2096893, 131071, 20023, 487, 3],(30223145490365729367654400/19342835657647600890160119:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c30 : Done ⟨1048447,[1048447, 131071, 75181, 20023, 487, 3],(472236648286964521369600/302232076910752943132391:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨2405791,[2405791, 2096893, 131071, 20023, 487, 3],(30223145490365729367654400/19342835657647600890160119:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c29
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c31 : Done ⟨1048573,[1048573, 1048447, 160183, 75181, 487, 3],(30223145490365729367654400/19342824402362562467127093:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c32 : Done ⟨1281463,[1281463, 1048447, 524287, 75181, 487, 3],(120892581961462917470617600/77371311019353378468406887:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c33 : Done ⟨524287,[524287, 160183, 75181, 8191, 487, 3],(118059162071741130342400/75558051946141737285351:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨1048573,[1048573, 1048447, 160183, 75181, 487, 3],(30223145490365729367654400/19342824402362562467127093:ℚ)⟩, ⟨1281463,[1281463, 1048447, 524287, 75181, 487, 3],(120892581961462917470617600/77371311019353378468406887:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact c31
    · exact c32
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c34 : Done ⟨160183,[160183, 75181, 8191, 487, 3],(225179981368524800/144115821956565273:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨524287,[524287, 160183, 75181, 8191, 487, 3],(118059162071741130342400/75558051946141737285351:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c33
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c35 : Done ⟨524221,[524221, 75181, 20023, 487, 3],(1801439850948198400/1152927175266030603:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c36 : Done ⟨75181,[75181, 20023, 8191, 487, 3],(28147497671065600/18014590206428313:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨524287,[524287, 131071, 75181, 20023, 8191, 487, 3],(1934281311383406679529881600/1237941406575400798202447001:ℚ)⟩, ⟨1048447,[1048447, 131071, 75181, 20023, 487, 3],(472236648286964521369600/302232076910752943132391:ℚ)⟩, ⟨160183,[160183, 75181, 8191, 487, 3],(225179981368524800/144115821956565273:ℚ)⟩, ⟨524221,[524221, 75181, 20023, 487, 3],(1801439850948198400/1152927175266030603:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl
    · exact c28
    · exact c30
    · exact c34
    · exact c35
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c37 : Done ⟨524287,[524287, 524221, 160183, 131071, 37591, 487, 3],(495176015714152109959649689600/316913423334673204756760378961:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c38 : Done ⟨262111,[262111, 160183, 131071, 37591, 487, 3],(472236648286964521369600/302233345358852807781573:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨524287,[524287, 524221, 160183, 131071, 37591, 487, 3],(495176015714152109959649689600/316913423334673204756760378961:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c37
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c39 : Done ⟨160183,[160183, 131071, 37591, 8191, 487, 3],(14757395258967641292800/9444828076022613887013:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨262111,[262111, 160183, 131071, 37591, 487, 3],(472236648286964521369600/302233345358852807781573:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c38
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c40 : Done ⟨37591,[37591, 20023, 8191, 487, 3],(14073748835532800/9007414911345243:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨75181,[75181, 20023, 8191, 487, 3],(28147497671065600/18014590206428313:ℚ)⟩, ⟨160183,[160183, 131071, 37591, 8191, 487, 3],(14757395258967641292800/9444828076022613887013:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact c36
    · exact c39
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c41 : Done ⟨8191,[8191, 2503, 487, 127, 37, 3],(219902325555200/140751631140447:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨15583,[15583, 8191, 2503, 127, 37, 3],(7036874417766400/4503763178771223:ℚ)⟩, ⟨16381,[16381, 2503, 487, 127, 37, 3],(439804651110400/281486078587677:ℚ)⟩, ⟨36037,[36037, 20023, 8191, 127, 3],(3518437208883200/2251851144704121:ℚ)⟩, ⟨37591,[37591, 20023, 8191, 487, 3],(14073748835532800/9007414911345243:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl
    · exact c6
    · exact c9
    · exact c21
    · exact c40
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c42 : Done ⟨20023,[20023, 15583, 9397, 3],(13743895347200/8796110968119:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c43 : Done ⟨20023,[20023, 18793, 487, 3],(858993459200/549762961179:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c44 : Done ⟨2503,[2503, 487, 127, 37, 3],(26843545600/17183693217:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨8191,[8191, 2503, 487, 127, 37, 3],(219902325555200/140751631140447:ℚ)⟩, ⟨20023,[20023, 15583, 9397, 3],(13743895347200/8796110968119:ℚ)⟩, ⟨20023,[20023, 18793, 487, 3],(858993459200/549762961179:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl
    · exact c41
    · exact c42
    · exact c43
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c45 : Done ⟨8191,[8191, 487, 313, 127, 37, 3],(27487790694400/17600983039137:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c46 : Done ⟨127,[127, 79, 61, 37, 3],(104857600/67933443:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨2503,[2503, 487, 127, 37, 3],(26843545600/17183693217:ℚ)⟩, ⟨8191,[8191, 487, 313, 127, 37, 3],(27487790694400/17600983039137:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact c44
    · exact c45
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c47 : Done ⟨61,[61, 37, 3, 5],(10240/6771:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨79,[79, 73, 61, 3],(1638400/1055361:ℚ)⟩, ⟨127,[127, 79, 61, 37, 3],(104857600/67933443:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact c1
    · exact c46
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c48 : Done ⟨37,[37, 31, 3, 5],(5120/3441:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨61,[61, 37, 3, 5],(10240/6771:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c47
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c49 : Done ⟨61,[61, 19, 3, 5],(5120/3477:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[]) (fuel:=29)
  · simp
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c50 : Done ⟨19,[19, 3, 5],(80/57:ℚ)⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨37,[37, 31, 3, 5],(5120/3441:ℚ)⟩, ⟨61,[61, 19, 3, 5],(5120/3477:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact c48
    · exact c49
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem c51 : Done ⟨1,[5, 5],1⟩ := by
  intro T st
  apply cut_sound st (done:=[⟨19,[19, 3, 5],(80/57:ℚ)⟩]) (fuel:=29)
  · intro k hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    subst k
    exact c50
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checked : Done ⟨1,[5, 5],1⟩ := c51
end Cut5High
end SquareGap

namespace SquareGap
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gap_11_odd : tree [11, 3, 31, 61] 1 (399122720882687/281474976710656:ℚ) (363/256:ℚ) 6 1 [11, 11] 1=true := by decide +kernel

end SquareGap

namespace SquareGap
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gap_11_twice : tree [11, 3, 5, 31, 61] 1 (332602267402239/281474976710656:ℚ) (605/512:ℚ) 12 1 [11, 11] 1=true := by decide +kernel

end SquareGap

namespace SquareGap
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gap_11_eight : tree [11, 3, 31, 43, 61, 257] 1 (388539921465343/281474976710656:ℚ) (2827/2048:ℚ) 5 1 [11] 1=true := by decide +kernel

end SquareGap

namespace SquareGap
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gap_11_high : tree [11, 31, 61] 128 (532163627843583/281474976710656:ℚ) (121/64:ℚ) 8 1 [11, 11] 1=true := by decide +kernel

end SquareGap

namespace SquareGap
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gap_181_odd : tree [181, 3, 8191, 16381] 1 (422122270752767/281474976710656:ℚ) (98283/65536:ℚ) 7 1 [181, 181] 1=true := by decide +kernel

end SquareGap

namespace SquareGap
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gap_181_twice : tree [181, 3, 5, 8191, 16381] 1 (351768558960639/281474976710656:ℚ) (163805/131072:ℚ) 9 1 [181, 181] 1=true := by decide +kernel

end SquareGap

namespace SquareGap
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gap_181_high : tree [181, 8191, 16381] 128 (562829694337023/281474976710656:ℚ) (32761/16384:ℚ) 8 1 [181, 181] 1=true := by decide +kernel

end SquareGap

namespace SquareGap
open SmallSquare Erdos1052.Core625

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem branch_5_odd {a : ℕ} {S : Finset ℕ} (h : Balance 5 2 a S)
    (large : 49≤a) (seed : 3∣2^a+1) : False := by
  have path : trace 5 (5^2+1) 3 [3, 7, 13]=true := by decide +kernel
  have sub : ([3, 7, 13]:List ℕ).toFinset⊆S := fun _ hm =>
    trace_sound h (dvd_refl _) seed path _ (List.mem_toFinset.mp hm)
  have st := initial_state (pool:=[5, 5]) (modulus:=1) (H:=75/64) h (by decide) large seed sub
    (by decide +kernel) (by intro p _ _; simp only [Nat.mod_one]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have endpoint : (75/64-1/2^48:ℚ)=329853488332799/281474976710656 := by norm_num
  rw [endpoint] at st
  exact Cut5Odd.checked _ st

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem branch_5_twice {a : ℕ} {S : Finset ℕ} (h : Balance 5 2 a S)
    (large : 49≤a) (seed : 5∣2^a+1) : False := by
  have path : trace 5 (5^2+1) 5 [7, 13]=true := by decide +kernel
  have sub : ([7, 13]:List ℕ).toFinset⊆S := fun _ hm =>
    trace_sound h (dvd_refl _) seed path _ (List.mem_toFinset.mp hm)
  have st := initial_state (pool:=[5]) (modulus:=1) (H:=25/16) h (by decide) large seed sub
    (by decide +kernel) (by intro p _ _; simp only [Nat.mod_one]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have endpoint : (25/16-1/2^48:ℚ)=439804651110399/281474976710656 := by norm_num
  rw [endpoint] at st
  exact Cut5Twice.checked _ st

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem branch_5_high {a : ℕ} {S : Finset ℕ} (h : Balance 5 2 a S)
    (large : 49≤a) (seed : 1∣2^a+1) (hi : 64∣a) : False := by
  have path : trace 5 (5^2+1) 1 [7, 13]=true := by decide +kernel
  have sub : ([7, 13]:List ℕ).toFinset⊆S := fun _ hm =>
    trace_sound h (dvd_refl _) seed path _ (List.mem_toFinset.mp hm)
  have st := initial_state (pool:=[5, 5]) (modulus:=128) (H:=25/16) h (by decide) large seed sub
    (by decide +kernel) (high_filter h (by decide) (by omega) hi) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have endpoint : (25/16-1/2^48:ℚ)=439804651110399/281474976710656 := by norm_num
  rw [endpoint] at st
  exact Cut5High.checked _ st

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem small_5_bound {a : ℕ} {S : Finset ℕ} (h : Balance 5 2 a S) : a≤48 := by
  by_contra! large
  by_cases m0 : a%2=1
  · have sk := seed_at (d:=1) (k:=a/1) (by omega : a=1*(a/1))
      (by exact ⟨(a/2),by omega⟩)
    exact branch_5_odd h large sk
  by_cases m1 : a%4=2
  · have sk := seed_at (d:=2) (k:=a/2) (by omega : a=2*(a/2))
      (by exact ⟨(a/4),by omega⟩)
    exact branch_5_twice h large sk
  by_cases m2 : a%8=4
  · have sk := seed_at (d:=4) (k:=a/4) (by omega : a=4*(a/4))
      (by exact ⟨(a/8),by omega⟩)
    exact collision_false h (dvd_refl _) sk
      (show collision 5 (5^2+1) 17 3 [17]=true by decide +kernel)
  by_cases m3 : a%16=8
  · have sk := seed_at (d:=8) (k:=a/8) (by omega : a=8*(a/8))
      (by exact ⟨(a/16),by omega⟩)
    exact collision_false h (dvd_refl _) sk
      (show collision 5 (5^2+1) 257 3 [11, 43, 257]=true by decide +kernel)
  by_cases m4 : a%32=16
  · have sk := seed_at (d:=16) (k:=a/16) (by omega : a=16*(a/16))
      (by exact ⟨(a/32),by omega⟩)
    exact collision_false h (dvd_refl _) sk
      (show collision 5 (5^2+1) 65537 3 [11, 83, 331, 65537]=true by decide +kernel)
  by_cases m5 : a%64=32
  · have sk := seed_at (d:=32) (k:=a/32) (by omega : a=32*(a/32))
      (by exact ⟨(a/64),by omega⟩)
    exact collision_false h (dvd_refl _) sk
      (show collision 5 (5^2+1) 4294967297 3 [107, 641, 335021, 3350209, 6700417]=true by decide +kernel)
  exact branch_5_high h large (one_dvd _) (by omega)

end SquareGap

namespace SquareGap
open SmallSquare Erdos1052.Core625

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem branch_11_odd {a : ℕ} {S : Finset ℕ} (h : Balance 11 2 a S)
    (large : 49≤a) (seed : 3∣2^a+1) : False := by
  have path : trace 11 (11^2+1) 3 [3, 31, 61]=true := by decide +kernel
  have sub : ([3, 31, 61]:List ℕ).toFinset⊆S := fun _ hm =>
    trace_sound h (dvd_refl _) seed path _ (List.mem_toFinset.mp hm)
  have st := initial_state (pool:=[11, 11]) (modulus:=1) (H:=363/256) h (by decide) large seed sub
    (by decide +kernel) (by intro p _ _; simp only [Nat.mod_one]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have endpoint : (363/256-1/2^48:ℚ)=399122720882687/281474976710656 := by norm_num
  rw [endpoint] at st
  exact tree_sound st gap_11_odd

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem branch_11_twice {a : ℕ} {S : Finset ℕ} (h : Balance 11 2 a S)
    (large : 49≤a) (seed : 5∣2^a+1) : False := by
  have path : trace 11 (11^2+1) 5 [3, 5, 31, 61]=true := by decide +kernel
  have sub : ([3, 5, 31, 61]:List ℕ).toFinset⊆S := fun _ hm =>
    trace_sound h (dvd_refl _) seed path _ (List.mem_toFinset.mp hm)
  have st := initial_state (pool:=[11, 11]) (modulus:=1) (H:=605/512) h (by decide) large seed sub
    (by decide +kernel) (by intro p _ _; simp only [Nat.mod_one]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have endpoint : (605/512-1/2^48:ℚ)=332602267402239/281474976710656 := by norm_num
  rw [endpoint] at st
  exact tree_sound st gap_11_twice

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem branch_11_eight {a : ℕ} {S : Finset ℕ} (h : Balance 11 2 a S)
    (large : 49≤a) (seed : 257∣2^a+1) : False := by
  have path : trace 11 (11^2+1) 257 [3, 31, 43, 61, 257]=true := by decide +kernel
  have sub : ([3, 31, 43, 61, 257]:List ℕ).toFinset⊆S := fun _ hm =>
    trace_sound h (dvd_refl _) seed path _ (List.mem_toFinset.mp hm)
  have st := initial_state (pool:=[11]) (modulus:=1) (H:=2827/2048) h (by decide) large seed sub
    (by decide +kernel) (by intro p _ _; simp only [Nat.mod_one]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have endpoint : (2827/2048-1/2^48:ℚ)=388539921465343/281474976710656 := by norm_num
  rw [endpoint] at st
  exact tree_sound st gap_11_eight

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem branch_11_high {a : ℕ} {S : Finset ℕ} (h : Balance 11 2 a S)
    (large : 49≤a) (seed : 1∣2^a+1) (hi : 64∣a) : False := by
  have path : trace 11 (11^2+1) 1 [31, 61]=true := by decide +kernel
  have sub : ([31, 61]:List ℕ).toFinset⊆S := fun _ hm =>
    trace_sound h (dvd_refl _) seed path _ (List.mem_toFinset.mp hm)
  have st := initial_state (pool:=[11, 11]) (modulus:=128) (H:=121/64) h (by decide) large seed sub
    (by decide +kernel) (high_filter h (by decide) (by omega) hi) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have endpoint : (121/64-1/2^48:ℚ)=532163627843583/281474976710656 := by norm_num
  rw [endpoint] at st
  exact tree_sound st gap_11_high

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem small_11_bound {a : ℕ} {S : Finset ℕ} (h : Balance 11 2 a S) : a≤48 := by
  by_contra! large
  by_cases m0 : a%2=1
  · have sk := seed_at (d:=1) (k:=a/1) (by omega : a=1*(a/1))
      (by exact ⟨(a/2),by omega⟩)
    exact branch_11_odd h large sk
  by_cases m1 : a%4=2
  · have sk := seed_at (d:=2) (k:=a/2) (by omega : a=2*(a/2))
      (by exact ⟨(a/4),by omega⟩)
    exact branch_11_twice h large sk
  by_cases m2 : a%8=4
  · have sk := seed_at (d:=4) (k:=a/4) (by omega : a=4*(a/4))
      (by exact ⟨(a/8),by omega⟩)
    exact collision_false h (dvd_refl _) sk
      (show collision 11 (11^2+1) 17 3 [17]=true by decide +kernel)
  by_cases m3 : a%16=8
  · have sk := seed_at (d:=8) (k:=a/8) (by omega : a=8*(a/8))
      (by exact ⟨(a/16),by omega⟩)
    exact branch_11_eight h large sk
  by_cases m4 : a%32=16
  · have sk := seed_at (d:=16) (k:=a/16) (by omega : a=16*(a/16))
      (by exact ⟨(a/32),by omega⟩)
    exact collision_false h (dvd_refl _) sk
      (show collision 11 (11^2+1) 65537 3 [83, 331, 65537]=true by decide +kernel)
  by_cases m5 : a%64=32
  · have sk := seed_at (d:=32) (k:=a/32) (by omega : a=32*(a/32))
      (by exact ⟨(a/64),by omega⟩)
    exact collision_false h (dvd_refl _) sk
      (show collision 11 (11^2+1) 4294967297 3 [5, 107, 349, 641, 27919, 55837, 335021, 3350209, 6700417]=true by decide +kernel)
  exact branch_11_high h large (one_dvd _) (by omega)

end SquareGap

namespace SquareGap
open SmallSquare Erdos1052.Core625

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem branch_181_odd {a : ℕ} {S : Finset ℕ} (h : Balance 181 2 a S)
    (large : 49≤a) (seed : 3∣2^a+1) : False := by
  have path : trace 181 (181^2+1) 3 [3, 8191, 16381]=true := by decide +kernel
  have sub : ([3, 8191, 16381]:List ℕ).toFinset⊆S := fun _ hm =>
    trace_sound h (dvd_refl _) seed path _ (List.mem_toFinset.mp hm)
  have st := initial_state (pool:=[181, 181]) (modulus:=1) (H:=98283/65536) h (by decide) large seed sub
    (by decide +kernel) (by intro p _ _; simp only [Nat.mod_one]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have endpoint : (98283/65536-1/2^48:ℚ)=422122270752767/281474976710656 := by norm_num
  rw [endpoint] at st
  exact tree_sound st gap_181_odd

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem branch_181_twice {a : ℕ} {S : Finset ℕ} (h : Balance 181 2 a S)
    (large : 49≤a) (seed : 5∣2^a+1) : False := by
  have path : trace 181 (181^2+1) 5 [3, 5, 8191, 16381]=true := by decide +kernel
  have sub : ([3, 5, 8191, 16381]:List ℕ).toFinset⊆S := fun _ hm =>
    trace_sound h (dvd_refl _) seed path _ (List.mem_toFinset.mp hm)
  have st := initial_state (pool:=[181, 181]) (modulus:=1) (H:=163805/131072) h (by decide) large seed sub
    (by decide +kernel) (by intro p _ _; simp only [Nat.mod_one]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have endpoint : (163805/131072-1/2^48:ℚ)=351768558960639/281474976710656 := by norm_num
  rw [endpoint] at st
  exact tree_sound st gap_181_twice

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem branch_181_high {a : ℕ} {S : Finset ℕ} (h : Balance 181 2 a S)
    (large : 49≤a) (seed : 1∣2^a+1) (hi : 64∣a) : False := by
  have path : trace 181 (181^2+1) 1 [8191, 16381]=true := by decide +kernel
  have sub : ([8191, 16381]:List ℕ).toFinset⊆S := fun _ hm =>
    trace_sound h (dvd_refl _) seed path _ (List.mem_toFinset.mp hm)
  have st := initial_state (pool:=[181, 181]) (modulus:=128) (H:=32761/16384) h (by decide) large seed sub
    (by decide +kernel) (high_filter h (by decide) (by omega) hi) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have endpoint : (32761/16384-1/2^48:ℚ)=562829694337023/281474976710656 := by norm_num
  rw [endpoint] at st
  exact tree_sound st gap_181_high

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem small_181_bound {a : ℕ} {S : Finset ℕ} (h : Balance 181 2 a S) : a≤48 := by
  by_contra! large
  by_cases m0 : a%2=1
  · have sk := seed_at (d:=1) (k:=a/1) (by omega : a=1*(a/1))
      (by exact ⟨(a/2),by omega⟩)
    exact branch_181_odd h large sk
  by_cases m1 : a%4=2
  · have sk := seed_at (d:=2) (k:=a/2) (by omega : a=2*(a/2))
      (by exact ⟨(a/4),by omega⟩)
    exact branch_181_twice h large sk
  by_cases m2 : a%8=4
  · have sk := seed_at (d:=4) (k:=a/4) (by omega : a=4*(a/4))
      (by exact ⟨(a/8),by omega⟩)
    exact collision_false h (dvd_refl _) sk
      (show collision 181 (181^2+1) 17 3 [17]=true by decide +kernel)
  by_cases m3 : a%16=8
  · have sk := seed_at (d:=8) (k:=a/8) (by omega : a=8*(a/8))
      (by exact ⟨(a/16),by omega⟩)
    exact collision_false h (dvd_refl _) sk
      (show collision 181 (181^2+1) 257 3 [11, 43, 257]=true by decide +kernel)
  by_cases m4 : a%32=16
  · have sk := seed_at (d:=16) (k:=a/16) (by omega : a=16*(a/16))
      (by exact ⟨(a/32),by omega⟩)
    exact collision_false h (dvd_refl _) sk
      (show collision 181 (181^2+1) 65537 3 [11, 83, 331, 65537]=true by decide +kernel)
  by_cases m5 : a%64=32
  · have sk := seed_at (d:=32) (k:=a/32) (by omega : a=32*(a/32))
      (by exact ⟨(a/64),by omega⟩)
    exact collision_false h (dvd_refl _) sk
      (show collision 181 (181^2+1) 4294967297 3 [5, 107, 349, 641, 27919, 55837, 335021, 3350209, 6700417]=true by decide +kernel)
  exact branch_181_high h large (one_dvd _) (by omega)

end SquareGap

namespace SmallSquare
theorem primal_of_prime {q : ℕ} (qp : q.Prime) : primal q=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true qp.two_le,List.all_eq_true.mpr ?_⟩
  intro m hm
  apply decide_eq_true
  by_cases lo : m<2
  · exact Or.inl lo
  right
  exact (Nat.prime_def_le_sqrt.mp qp).2 m (by omega) (by have := List.mem_range.mp hm; omega)

def listedTrace (table : List ℕ) (z c b : ℕ) : List ℕ → Bool
  | [] => true
  | p::ps => listedTrace table z c b ps && (decide (p∈table) &&
      decide (p≠2 ∧ p≠z ∧ (p∣c ∨ p∣b ∨ ∃ t∈ps,p∣t+1)))

theorem recover_trace {table : List ℕ} (pr : ∀ p∈table,p.Prime) {z c b : ℕ} (L : List ℕ)
    (ok : listedTrace table z c b L=true) : trace z c b L=true := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨old,extra⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨mem,div⟩ := Bool.and_eq_true_iff.mp extra
    exact Bool.and_eq_true_iff.mpr ⟨ih old,Bool.and_eq_true_iff.mpr
      ⟨primal_of_prime (pr p (of_decide_eq_true mem)),div⟩⟩

def finiteRow (table : List ℕ) (z a q : ℕ) (L : List ℕ) : Bool :=
  listedTrace table z (z^2+1) (2^a+1) L &&
    (if q=0 then decide (2^(a+2)∣(z^2+1)*∏ t∈L.toFinset,(t+1))
     else decide (q∈table ∧ q≠2 ∧ q≠z ∧ q*q∣(2^a+1)*(z^2+1)*∏ t∈L.toFinset,(t+1)))

theorem finite_impossible {table : List ℕ} (pr : ∀ p∈table,p.Prime) {z a q : ℕ}
    {S : Finset ℕ} (h : Balance z 2 a S) (z2 : z≠2) {L : List ℕ}
    (proof : finiteRow table z a q L=true) : False := by
  obtain ⟨ok,evidence⟩ := Bool.and_eq_true_iff.mp proof
  have traced := recover_trace pr L ok
  by_cases zero : q=0
  · rw [if_pos zero] at evidence
    have sub : L.toFinset⊆S := fun t tm =>
      trace_sound h (dvd_refl _) (dvd_refl _) traced t (List.mem_toFinset.mp tm)
    have contain := Finset.prod_dvd_prod_of_subset _ _ (fun t : ℕ => t+1) sub
    have big : 2^(a+2)∣(2^a+1)*(z^2+1)*∏ t∈S,(t+1) := by
      rw [Nat.mul_assoc]
      exact ((of_decide_eq_true evidence).trans (mul_dvd_mul (dvd_refl _) contain)).mul_left _
    rw [h.eqn,pow_succ 2 (a+1),Nat.mul_assoc] at big
    have even := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<2^(a+1)) big
    have od : Odd (z^2*∏ t∈S,t) := ((h.prime.odd_of_ne_two z2).pow).mul
      (Finset.prod_induction _ _ (fun _ _ => Odd.mul) odd_one fun t tm => (h.simple t tm).1.odd_of_ne_two (h.simple t tm).2)
    exact (Nat.not_even_iff_odd.mpr od) (even_iff_two_dvd.mpr even)
  · rw [if_neg zero] at evidence
    obtain ⟨mem,other⟩ := of_decide_eq_true evidence
    exact collision_false h (dvd_refl _) (dvd_refl _) (Bool.and_eq_true_iff.mpr
      ⟨traced,Bool.and_eq_true_iff.mpr ⟨primal_of_prime (pr q mem),decide_eq_true other⟩⟩)

end SmallSquare

namespace SquareSeedLucas

def primeList : List ℕ → Prop
  | [] => True
  | q::xs => q.Prime ∧ primeList xs

theorem prime_mem {q : ℕ} (qp : q.Prime) (L : List ℕ) (pr : primeList L) (dd : q∣L.prod) : q∈L := by
  induction L with
  | nil => exact False.elim (qp.not_dvd_one (by simpa using dd))
  | cons r rs ih =>
    rcases qp.dvd_mul.mp (by simpa using dd : q∣r*rs.prod) with hit|hit
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq qp pr.1).mp hit))
    · exact List.mem_cons.mpr (Or.inr (ih pr.2 hit))

def fast {M : Type*} [CommMonoid M] : ℕ → ℕ → M → M → M
  | 0,_,_,acc => acc
  | t+1,k,a,acc => if k=0 then acc else fast t (k/2) (a*a) (if k%2=1 then acc*a else acc)

theorem fast_eq {M : Type*} [CommMonoid M] (t k : ℕ) (a acc : M) (hk : k<2^t) :
    fast t k a acc=acc*a^k := by
  induction t generalizing k a acc with
  | zero =>
    have kz : k=0 := by simpa using hk
    simp [kz,fast]
  | succ t ih =>
    by_cases kz : k=0
    · simp [kz,fast]
    have half : k/2<2^t := by rw [pow_succ] at hk; omega
    have split : a^k=(a*a)^(k/2)*a^(k%2) := by
      calc a^k = a^(2*(k/2)+k%2) := by congr 1; omega
           _ = _ := by rw [pow_add,pow_mul,pow_two]
    rw [fast,if_neg kz,ih _ _ _ half,split]
    by_cases b : k%2=1
    · simp [b,mul_assoc,mul_left_comm,mul_comm]
    · have zero : k%2=0 := by omega
      simp [zero]

theorem lucas {n : ℕ} (a : ZMod n) (L : List ℕ) (fact : L.prod=n-1) (pr : primeList L)
    (bound : n-1<2^48) (full : fast 48 (n-1) a 1=1)
    (partialPowers : L.all (fun q => decide (fast 48 ((n-1)/q) a 1≠1))=true) : n.Prime := by
  apply lucas_primality n a (by simpa only [fast_eq _ _ _ _ bound,one_mul] using full)
  intro q qp dd
  have found := of_decide_eq_true (List.all_eq_true.mp partialPowers q (prime_mem qp L pr (fact ▸ dd)))
  simpa only [fast_eq _ _ _ _ ((Nat.div_le_self _ _).trans_lt bound),one_mul] using found

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_2113 : Nat.Prime 2113 := by
  apply lucas (5:ZMod 2113) [2,2,2,2,2,2,3,11] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_2179 : Nat.Prime 2179 := by
  apply lucas (7:ZMod 2179) [2,3,3,11,11] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_2203 : Nat.Prime 2203 := by
  apply lucas (5:ZMod 2203) [2,3,367] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_2213 : Nat.Prime 2213 := by
  apply lucas (2:ZMod 2213) [2,2,7,79] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_2393 : Nat.Prime 2393 := by
  apply lucas (3:ZMod 2393) [2,2,2,13,23] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_2731 : Nat.Prime 2731 := by
  apply lucas (3:ZMod 2731) [2,3,5,7,13] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_2887 : Nat.Prime 2887 := by
  apply lucas (5:ZMod 2887) [2,3,13,37] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_4051 : Nat.Prime 4051 := by
  apply lucas (10:ZMod 4051) [2,3,3,3,3,5,5] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_5419 : Nat.Prime 5419 := by
  apply lucas (3:ZMod 5419) [2,3,3,7,43] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_5801 : Nat.Prime 5801 := by
  apply lucas (3:ZMod 5801) [2,2,2,5,5,29] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_8191 : Nat.Prime 8191 := by
  apply lucas (17:ZMod 8191) [2,3,3,5,7,13] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_8221 : Nat.Prime 8221 := by
  apply lucas (2:ZMod 8221) [2,2,3,5,137] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_8269 : Nat.Prime 8269 := by
  apply lucas (2:ZMod 8269) [2,2,3,13,53] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_8707 : Nat.Prime 8707 := by
  apply lucas (5:ZMod 8707) [2,3,1451] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_10039 : Nat.Prime 10039 := by
  apply lucas (3:ZMod 10039) [2,3,7,239] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_10429 : Nat.Prime 10429 := by
  apply lucas (7:ZMod 10429) [2,2,3,11,79] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_13159 : Nat.Prime 13159 := by
  apply lucas (3:ZMod 13159) [2,3,3,17,43] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_15271 : Nat.Prime 15271 := by
  apply lucas (11:ZMod 15271) [2,3,5,509] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_16381 : Nat.Prime 16381 := by
  apply lucas (2:ZMod 16381) [2,2,3,3,5,7,13] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_17449 : Nat.Prime 17449 := by
  apply lucas (14:ZMod 17449) [2,2,2,3,727] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_20857 : Nat.Prime 20857 := by
  apply lucas (10:ZMod 20857) [2,2,2,3,11,79] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_21803 : Nat.Prime 21803 := by
  apply lucas (2:ZMod 21803) [2,11,991] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_26317 : Nat.Prime 26317 := by
  apply lucas (6:ZMod 26317) [2,2,3,3,17,43] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_27919 : Nat.Prime 27919 := by
  apply lucas (3:ZMod 27919) [2,3,3,3,11,47] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_30841 : Nat.Prime 30841 := by
  apply lucas (7:ZMod 30841) [2,2,2,3,5,257] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_43331 : Nat.Prime 43331 := by
  apply lucas (2:ZMod 43331) [2,5,7,619] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_43691 : Nat.Prime 43691 := by
  apply lucas (6:ZMod 43691) [2,5,17,257] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_55837 : Nat.Prime 55837 := by
  apply lucas (5:ZMod 55837) [2,2,3,3,3,11,47] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_61681 : Nat.Prime 61681 := by
  apply lucas (29:ZMod 61681) [2,2,2,2,3,5,257] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_65537 : Nat.Prime 65537 := by
  apply lucas (3:ZMod 65537) [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_67759 : Nat.Prime 67759 := by
  apply lucas (6:ZMod 67759) [2,3,23,491] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_75641 : Nat.Prime 75641 := by
  apply lucas (3:ZMod 75641) [2,2,2,5,31,61] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_86171 : Nat.Prime 86171 := by
  apply lucas (7:ZMod 86171) [2,5,7,1231] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_87211 : Nat.Prime 87211 := by
  apply lucas (13:ZMod 87211) [2,3,3,3,5,17,19] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_115903 : Nat.Prime 115903 := by
  apply lucas (3:ZMod 115903) [2,3,3,47,137] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_116131 : Nat.Prime 116131 := by
  apply lucas (2:ZMod 116131) [2,3,5,7,7,79] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_174763 : Nat.Prime 174763 := by
  apply lucas (17:ZMod 174763) [2,3,3,7,19,73] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_252283 : Nat.Prime 252283 := by
  apply lucas (3:ZMod 252283) [2,3,19,2213] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),prime_2213,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_335021 : Nat.Prime 335021 := by
  apply lucas (2:ZMod 335021) [2,2,5,7,2393] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),prime_2393,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_920753 : Nat.Prime 920753 := by
  apply lucas (3:ZMod 920753) [2,2,2,2,7,8221] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),prime_8221,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_2796203 : Nat.Prime 2796203 := by
  apply lucas (5:ZMod 2796203) [2,23,89,683] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_2991673 : Nat.Prime 2991673 := by
  apply lucas (7:ZMod 2991673) [2,2,2,3,3,37,1123] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_3033169 : Nat.Prime 3033169 := by
  apply lucas (7:ZMod 3033169) [2,2,2,2,3,29,2179] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),prime_2179,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_3350209 : Nat.Prime 3350209 := by
  apply lucas (13:ZMod 3350209) [2,2,2,2,2,2,3,17449] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),prime_17449,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_6700417 : Nat.Prime 6700417 := by
  apply lucas (5:ZMod 6700417) [2,2,2,2,2,2,2,3,17449] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),prime_17449,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_10589741 : Nat.Prime 10589741 := by
  apply lucas (2:ZMod 10589741) [2,2,5,7,75641] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),prime_75641,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_15790321 : Nat.Prime 15790321 := by
  apply lucas (19:ZMod 15790321) [2,2,2,2,3,3,5,7,13,241] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_18837001 : Nat.Prime 18837001 := by
  apply lucas (19:ZMod 18837001) [2,2,2,3,3,5,5,5,7,13,23] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_22253377 : Nat.Prime 22253377 := by
  apply lucas (5:ZMod 22253377) [2,2,2,2,2,2,3,115903] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),prime_115903,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_22366891 : Nat.Prime 22366891 := by
  apply lucas (3:ZMod 22366891) [2,3,3,5,7,13,2731] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),prime_2731,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_25781083 : Nat.Prime 25781083 := by
  apply lucas (5:ZMod 25781083) [2,3,37,116131] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),prime_116131,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_715827883 : Nat.Prime 715827883 := by
  apply lucas (5:ZMod 715827883) [2,3,7,11,31,151,331] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_2139127681 : Nat.Prime 2139127681 := by
  apply lucas (14:ZMod 2139127681) [2,2,2,2,2,2,2,3,5,17,65537] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),prime_65537,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_2931542417 : Nat.Prime 2931542417 := by
  apply lucas (3:ZMod 2931542417) [2,2,2,2,11,1913,8707] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),prime_8707,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_4278255361 : Nat.Prime 4278255361 := by
  apply lucas (23:ZMod 4278255361) [2,2,2,2,2,2,2,2,3,5,17,65537] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),prime_65537,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_8831418697 : Nat.Prime 8831418697 := by
  apply lucas (15:ZMod 8831418697) [2,2,2,3,3,41,2991673] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),prime_2991673,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_165768537521 : Nat.Prime 165768537521 := by
  apply lucas (3:ZMod 165768537521) [2,2,2,2,5,47,2887,15271] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),prime_2887,prime_15271,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem prime_2932031007403 : Nat.Prime 2932031007403 := by
  apply lucas (3:ZMod 2932031007403) [2,3,7,7,43,127,337,5419] (by decide +kernel)
  · exact ⟨(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),(by norm_num),prime_5419,trivial⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

end SquareSeedLucas


namespace SmallSquare
def seedPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53, 59, 61, 79, 83, 101, 107, 109, 113, 139, 149, 151, 157, 199, 227, 229, 241, 251, 257, 269, 271, 331, 337, 349, 353, 397, 433, 457, 557, 641, 673, 683, 967, 971, 1013, 1069, 1361, 1429, 1613, 1637, 1777, 2113, 2203, 2731, 4051, 5419, 5801, 8191, 8269, 10039, 10429, 13159, 16381, 20857, 21803, 26317, 27919, 30841, 43331, 43691, 55837, 61681, 65537, 67759, 86171, 87211, 174763, 252283, 335021, 920753, 2796203, 3033169, 3350209, 6700417, 10589741, 15790321, 18837001, 22253377, 22366891, 25781083, 715827883, 2139127681, 2931542417, 4278255361, 8831418697, 165768537521, 2932031007403]

theorem seedPrimeList : SquareSeedLucas.primeList seedPrimes := by
  exact ⟨(by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5), (by norm_num : Nat.Prime 7), (by norm_num : Nat.Prime 11), (by norm_num : Nat.Prime 13), (by norm_num : Nat.Prime 17), (by norm_num : Nat.Prime 19), (by norm_num : Nat.Prime 23), (by norm_num : Nat.Prime 29), (by norm_num : Nat.Prime 31), (by norm_num : Nat.Prime 37), (by norm_num : Nat.Prime 41), (by norm_num : Nat.Prime 43), (by norm_num : Nat.Prime 53), (by norm_num : Nat.Prime 59), (by norm_num : Nat.Prime 61), (by norm_num : Nat.Prime 79), (by norm_num : Nat.Prime 83), (by norm_num : Nat.Prime 101), (by norm_num : Nat.Prime 107), (by norm_num : Nat.Prime 109), (by norm_num : Nat.Prime 113), (by norm_num : Nat.Prime 139), (by norm_num : Nat.Prime 149), (by norm_num : Nat.Prime 151), (by norm_num : Nat.Prime 157), (by norm_num : Nat.Prime 199), (by norm_num : Nat.Prime 227), (by norm_num : Nat.Prime 229), (by norm_num : Nat.Prime 241), (by norm_num : Nat.Prime 251), (by norm_num : Nat.Prime 257), (by norm_num : Nat.Prime 269), (by norm_num : Nat.Prime 271), (by norm_num : Nat.Prime 331), (by norm_num : Nat.Prime 337), (by norm_num : Nat.Prime 349), (by norm_num : Nat.Prime 353), (by norm_num : Nat.Prime 397), (by norm_num : Nat.Prime 433), (by norm_num : Nat.Prime 457), (by norm_num : Nat.Prime 557), (by norm_num : Nat.Prime 641), (by norm_num : Nat.Prime 673), (by norm_num : Nat.Prime 683), (by norm_num : Nat.Prime 967), (by norm_num : Nat.Prime 971), (by norm_num : Nat.Prime 1013), (by norm_num : Nat.Prime 1069), (by norm_num : Nat.Prime 1361), (by norm_num : Nat.Prime 1429), (by norm_num : Nat.Prime 1613), (by norm_num : Nat.Prime 1637), (by norm_num : Nat.Prime 1777), SquareSeedLucas.prime_2113, SquareSeedLucas.prime_2203, SquareSeedLucas.prime_2731, SquareSeedLucas.prime_4051, SquareSeedLucas.prime_5419, SquareSeedLucas.prime_5801, SquareSeedLucas.prime_8191, SquareSeedLucas.prime_8269, SquareSeedLucas.prime_10039, SquareSeedLucas.prime_10429, SquareSeedLucas.prime_13159, SquareSeedLucas.prime_16381, SquareSeedLucas.prime_20857, SquareSeedLucas.prime_21803, SquareSeedLucas.prime_26317, SquareSeedLucas.prime_27919, SquareSeedLucas.prime_30841, SquareSeedLucas.prime_43331, SquareSeedLucas.prime_43691, SquareSeedLucas.prime_55837, SquareSeedLucas.prime_61681, SquareSeedLucas.prime_65537, SquareSeedLucas.prime_67759, SquareSeedLucas.prime_86171, SquareSeedLucas.prime_87211, SquareSeedLucas.prime_174763, SquareSeedLucas.prime_252283, SquareSeedLucas.prime_335021, SquareSeedLucas.prime_920753, SquareSeedLucas.prime_2796203, SquareSeedLucas.prime_3033169, SquareSeedLucas.prime_3350209, SquareSeedLucas.prime_6700417, SquareSeedLucas.prime_10589741, SquareSeedLucas.prime_15790321, SquareSeedLucas.prime_18837001, SquareSeedLucas.prime_22253377, SquareSeedLucas.prime_22366891, SquareSeedLucas.prime_25781083, SquareSeedLucas.prime_715827883, SquareSeedLucas.prime_2139127681, SquareSeedLucas.prime_2931542417, SquareSeedLucas.prime_4278255361, SquareSeedLucas.prime_8831418697, SquareSeedLucas.prime_165768537521, SquareSeedLucas.prime_2932031007403, trivial⟩

theorem seed_prime (p : ℕ) (mem : p∈seedPrimes) : p.Prime := by
  have general : ∀ L : List ℕ, SquareSeedLucas.primeList L → p∈L → p.Prime := by
    intro L
    induction L with
    | nil => simp
    | cons q qs ih =>
      intro hp hm
      rcases List.mem_cons.mp hm with rfl|hm
      · exact hp.1
      · exact ih hp.2 hm
  exact general seedPrimes seedPrimeList mem

def finiteRows5 : ℕ → ℕ × List ℕ
  | 5 => (3, [11])
  | 6 => (13, [])
  | 7 => (3, [11, 43])
  | 8 => (3, [11, 43, 257])
  | 9 => (3, [])
  | 10 => (7, [13, 41])
  | 11 => (3, [683])
  | 12 => (11, [241])
  | 13 => (3, [683, 2731])
  | 14 => (3, [29, 113])
  | 15 => (3, [11, 83, 331])
  | 16 => (3, [11, 83, 331, 65537])
  | 17 => (3, [11, 83, 331, 43691])
  | 18 => (13, [])
  | 19 => (3, [11, 83, 331, 43691, 174763])
  | 20 => (7, [13, 30841, 61681])
  | 21 => (3, [11, 17, 43, 271, 5419])
  | 22 => (7, [13, 2113])
  | 23 => (3, [11, 17, 43, 271, 5419, 2796203])
  | 24 => (3, [11, 43, 257])
  | 25 => (13, [1013, 4051])
  | 26 => (3, [53, 269, 1613])
  | 27 => (3, [23, 21803, 87211])
  | 28 => (11, [967, 5801, 15790321])
  | 29 => (7, [13, 3033169])
  | 30 => (13, [])
  | 31 => (7, [13, 3033169, 715827883])
  | 32 => (3, [107, 641, 335021, 3350209, 6700417])
  | 33 => (7, [13, 10429, 20857])
  | 34 => (7, [13, 13159, 26317])
  | 35 => (43, [86171])
  | 36 => (11, [241])
  | 37 => (17, [920753, 25781083])
  | 38 => (229, [457])
  | 39 => (7, [13, 251, 10039, 22366891])
  | 40 => (17, [101, 10589741, 2139127681, 4278255361])
  | 41 => (7, [13, 83])
  | 42 => (13, [1429])
  | 43 => (7, [13, 83, 2932031007403])
  | 44 => (7, [13, 2931542417])
  | 45 => (11, [67759, 18837001])
  | 46 => (13, [1013])
  | 47 => (7, [13, 165768537521])
  | 48 => (13, [1637, 22253377])
  | _ => (0,[])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rows_5 : ∀ i : Fin 44, let a:=i.val+5
    finiteRow seedPrimes 5 a (finiteRows5 a).1 (finiteRows5 a).2=true := by decide +kernel

theorem no_small_5 {a : ℕ} {S : Finset ℕ} (h : Balance 5 2 a S) (age : 5≤a) (hi : a≤48) : False := by
  have row := rows_5 ⟨a-5,by omega⟩
  dsimp only at row
  rw [show a-5+5=a by omega] at row
  exact finite_impossible seed_prime h (by decide) row

def finiteRows11 : ℕ → ℕ × List ℕ
  | 5 => (0, [3, 31, 61])
  | 6 => (0, [3, 5, 7, 13, 31, 61])
  | 7 => (0, [3, 31, 43, 61])
  | 8 => (0, [3, 31, 43, 61, 257])
  | 9 => (3, [5, 19])
  | 10 => (5, [])
  | 11 => (3, [5, 19, 683])
  | 12 => (3, [17])
  | 13 => (3, [5, 19, 683, 2731])
  | 14 => (5, [19, 29, 113])
  | 15 => (3, [83, 331])
  | 16 => (3, [83, 331, 65537])
  | 17 => (3, [83, 331, 43691])
  | 18 => (5, [19, 37, 109])
  | 19 => (3, [83, 331, 43691, 174763])
  | 20 => (5, [19, 29, 2203, 30841, 61681])
  | 21 => (3, [5, 17, 271, 5419])
  | 22 => (5, [19, 151, 199, 397, 2113])
  | 23 => (3, [5, 17, 271, 5419, 2796203])
  | 24 => (13, [337, 673])
  | 25 => (13, [1013, 4051])
  | 26 => (5, [79, 157, 269, 1613])
  | 27 => (5, [19, 79, 21803, 87211])
  | 28 => (3, [5, 17, 19, 227, 1361, 5801, 15790321])
  | 29 => (5, [59, 79, 157, 43331, 3033169])
  | 30 => (5, [])
  | 31 => (5, [59, 79, 157, 43331, 3033169, 715827883])
  | 32 => (5, [349, 27919, 55837, 335021, 3350209, 6700417])
  | 33 => (5, [19, 149, 683, 10429, 20857])
  | 34 => (5, [13159, 26317])
  | 35 => (43, [86171])
  | 36 => (31, [61, 433])
  | 37 => (7, [1777, 25781083])
  | 38 => (229, [457])
  | 39 => (31, [61, 557, 22366891])
  | 40 => (17, [101, 10589741, 2139127681, 4278255361])
  | 41 => (5, [59, 1069, 252283, 8831418697])
  | 42 => (13, [1429])
  | 43 => (5, [59, 1069, 252283, 8831418697, 2932031007403])
  | 44 => (5, [59, 353, 8269, 2931542417])
  | 45 => (5, [19, 139, 67759, 18837001])
  | 46 => (13, [1013])
  | 47 => (7, [165768537521])
  | 48 => (3, [83, 331, 971, 1637, 65537, 22253377])
  | _ => (0,[])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rows_11 : ∀ i : Fin 44, let a:=i.val+5
    finiteRow seedPrimes 11 a (finiteRows11 a).1 (finiteRows11 a).2=true := by decide +kernel

theorem no_small_11 {a : ℕ} {S : Finset ℕ} (h : Balance 11 2 a S) (age : 5≤a) (hi : a≤48) : False := by
  have row := rows_11 ⟨a-5,by omega⟩
  dsimp only at row
  rw [show a-5+5=a by omega] at row
  exact finite_impossible seed_prime h (by decide) row

def finiteRows181 : ℕ → ℕ × List ℕ
  | 5 => (3, [11])
  | 6 => (0, [3, 5, 7, 13, 8191, 16381])
  | 7 => (3, [11, 43])
  | 8 => (3, [11, 43, 257])
  | 9 => (3, [5, 19])
  | 10 => (5, [])
  | 11 => (3, [5, 19, 683])
  | 12 => (11, [241])
  | 13 => (3, [5, 19, 683, 2731])
  | 14 => (5, [19, 29, 113])
  | 15 => (3, [11, 83, 331])
  | 16 => (3, [11, 83, 331, 65537])
  | 17 => (3, [11, 83, 331, 43691])
  | 18 => (5, [19, 37, 109])
  | 19 => (3, [11, 83, 331, 43691, 174763])
  | 20 => (5, [19, 29, 2203, 30841, 61681])
  | 21 => (3, [5, 11, 17, 43, 271, 5419])
  | 22 => (5, [19, 151, 199, 397, 2113])
  | 23 => (3, [5, 11, 17, 43, 271, 5419, 2796203])
  | 24 => (3, [11, 43, 257])
  | 25 => (13, [1013, 4051])
  | 26 => (5, [79, 157, 269, 1613])
  | 27 => (5, [19, 79, 21803, 87211])
  | 28 => (11, [967, 5801, 15790321])
  | 29 => (5, [59, 79, 157, 43331, 3033169])
  | 30 => (5, [])
  | 31 => (5, [59, 79, 157, 43331, 3033169, 715827883])
  | 32 => (5, [349, 27919, 55837, 335021, 3350209, 6700417])
  | 33 => (5, [19, 149, 683, 10429, 20857])
  | 34 => (5, [13159, 26317])
  | 35 => (43, [86171])
  | 36 => (11, [241])
  | 37 => (7, [1777, 25781083])
  | 38 => (229, [457])
  | 39 => (5, [19, 683, 2731, 10039, 22366891])
  | 40 => (17, [101, 10589741, 2139127681, 4278255361])
  | 41 => (5, [59, 1069, 252283, 8831418697])
  | 42 => (13, [1429])
  | 43 => (5, [59, 1069, 252283, 8831418697, 2932031007403])
  | 44 => (5, [59, 353, 8269, 2931542417])
  | 45 => (11, [67759, 18837001])
  | 46 => (13, [1013])
  | 47 => (7, [165768537521])
  | 48 => (3, [11, 83, 331, 971, 1637, 65537, 22253377])
  | _ => (0,[])

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem rows_181 : ∀ i : Fin 44, let a:=i.val+5
    finiteRow seedPrimes 181 a (finiteRows181 a).1 (finiteRows181 a).2=true := by decide +kernel

theorem no_small_181 {a : ℕ} {S : Finset ℕ} (h : Balance 181 2 a S) (age : 5≤a) (hi : a≤48) : False := by
  have row := rows_181 ⟨a-5,by omega⟩
  dsimp only at row
  rw [show a-5+5=a by omega] at row
  exact finite_impossible seed_prime h (by decide) row

end SmallSquare
namespace SquareGap
theorem no_residual_square {z a : ℕ} {S : Finset ℕ} (h : SmallSquare.Balance z 2 a S)
    (root : z=5 ∨ z=11 ∨ z=181) (age : 5≤a) : False := by
  rcases root with rfl|rfl|rfl
  · exact SmallSquare.no_small_5 h age (small_5_bound h)
  · exact SmallSquare.no_small_11 h age (small_11_bound h)
  · exact SmallSquare.no_small_181 h age (small_181_bound h)
end SquareGap

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2.H2 := by
  intro z a S roots age simple out eq
  have zp : z.Prime := by rcases roots with rfl|rfl|rfl <;> norm_num
  exact False.elim (SquareGap.no_residual_square ⟨zp,simple,out,eq⟩ roots age)

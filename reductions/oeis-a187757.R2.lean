import OMAStatements.S_oeis_a187757
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Field.ZMod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
For the four prime forms of OEIS A187757 we compute the exact
squarefree-period sieve, including its exceptional primes. A telescoping
comparison bounds its normalized density independently of n and the sieve.
The global conjecture is equivalent to the stated short-interval condition,
with a separate term for small prime values that divide the sieving modulus.
Source: https://oeis.org/A187757 (Zhi-Wei Sun).
-/
namespace OMA.R_oeis_a187757_R2
open Finset
open scoped BigOperators

private def base (p : ℕ) : ℚ := (p:ℚ)^3*((p:ℚ)-4)/((p:ℚ)-1)^4

theorem base_le_one {p : ℕ} (hp : 5≤p) : base p ≤ 1 := by
  have h : (5:ℚ)≤p := by exact_mod_cast hp
  have pos : 0<(p:ℚ)-1 := by linarith
  rw [base,div_le_iff₀ (pow_pos pos 4)]
  nlinarith [sq_nonneg ((p:ℚ)-1)]

theorem base_nonneg {p : ℕ} (hp : 5≤p) : 0≤base p := by
  have h : (5:ℚ)≤p := by exact_mod_cast hp
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)

/-- Even the product over all integers at least five telescopes. -/
theorem telescoping (N : ℕ) : (∏ k ∈ range N,base (k+5)) =
    3*((N:ℚ)+4)^3/(32*((N:ℚ)+1)*((N:ℚ)+2)*((N:ℚ)+3)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [prod_range_succ,ih]
    unfold base
    push_cast
    have h1 : (N:ℚ)+1≠0 := by positivity
    have h2 : (N:ℚ)+2≠0 := by positivity
    have h3 : (N:ℚ)+3≠0 := by positivity
    have h4 : (N:ℚ)+4≠0 := by positivity
    simp only [show (N:ℚ)+5-1=N+4 by ring,show (N:ℚ)+5-4=N+1 by ring,
      show (N:ℚ)+1+1=N+2 by ring,show (N:ℚ)+1+2=N+3 by ring,
      show (N:ℚ)+1+3=N+4 by ring,show (N:ℚ)+1+4=N+5 by ring]
    field_simp

theorem baseline_lower (N : ℕ) : (3/32:ℚ) ≤ ∏ k ∈ range N,base (k+5) := by
  rw [telescoping,le_div_iff₀ (by positivity)]
  have h : 0≤(N:ℚ) := by positivity
  nlinarith [sq_nonneg (N:ℚ)]

/-- Product of the four forms, with y = n − x, in any commutative ring. -/
private def forms {R : Type*} [CommRing R] (n : ℕ) (x : R) : R :=
  (6*x-1)*(6*x+1)*(6*((n:R)-x)+1)*(6*((n:R)-x)+5)

/-- Number of residue classes passing the coprimality sieve. -/
private noncomputable def survivors (m n : ℕ) : ℕ :=
  Nat.card {x : ZMod m // IsUnit (forms n x)}

theorem survivors_mul {m k : ℕ} (n : ℕ) (h : m.Coprime k) :
    survivors (m*k) n = survivors m n * survivors k n := by
  let e := ZMod.chineseRemainder h
  have H (x : ZMod (m*k)) : IsUnit (forms n x) ↔
      IsUnit (forms n (e x).1) ∧ IsUnit (forms n (e x).2) := by
    have I : IsUnit (forms n x) ↔ IsUnit (e (forms n x)) :=
      ⟨fun hu => hu.map e,fun hu => by simpa using hu.map e.symm⟩
    rw [I,Prod.isUnit_iff]
    have h6 : e 6 = 6 := map_natCast e 6
    have h5 : e 5 = 5 := map_natCast e 5
    simp [forms,h6,h5]
  unfold survivors
  rw [← Nat.card_prod]
  exact Nat.card_congr ((e.toEquiv.subtypeEquiv H).trans Equiv.subtypeProdEquivProd)

private def bad {p : ℕ} [NeZero p] (a : ZMod p) : Finset (ZMod p) := {a+4,a,0,-2}

private theorem numeral_ne {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    (2:ZMod p) ≠ 0 ∧ (4:ZMod p) ≠ 0 ∧ (6:ZMod p) ≠ 0 := by
  have P : p.Prime := Fact.out
  have lt (k : ℕ) (h : 0 < k) (h' : k < p) : (k:ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun hd => (Nat.le_of_dvd h hd).not_gt h'
  have h6 : ¬ p ∣ 6 := by
    intro hd
    rcases P.dvd_mul.mp (show p ∣ 2*3 from hd) with ht | ht
    · have := Nat.le_of_dvd (by decide : 0 < 2) ht
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) ht
      omega
  exact ⟨lt 2 (by decide) (by omega),lt 4 (by decide) (by omega),
    fun he => h6 ((ZMod.natCast_eq_zero_iff 6 p).mp he)⟩

private theorem bad_card {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (a : ZMod p) :
    (bad a).card = if a=0 ∨ a+2=0 ∨ a+4=0 ∨ a+6=0 then 3 else 4 := by
  obtain ⟨h2,h4,h6⟩ := numeral_ne hp
  have d : (0:ZMod p) ≠ -2 := fun h => h2 (by linear_combination h)
  have e : a+4 ≠ a := fun h => h4 (by linear_combination h)
  have r : a = -2 ↔ a+2=0 := by constructor <;> intro h <;> linear_combination h
  have s : a+4 = -2 ↔ a+6=0 := by constructor <;> intro h <;> linear_combination h
  simp only [bad,Finset.card_insert_eq_ite,Finset.card_singleton,Finset.mem_insert,
    Finset.mem_singleton,e,d,r,s,false_or,if_false]
  by_cases A : a=0
  · simp [A,h2,h4,h6]
  · by_cases B : a+2=0
    · have C : a+4 ≠ 0 := fun h => h2 (by linear_combination h - B)
      have D : a+6 ≠ 0 := fun h => h4 (by linear_combination h - B)
      simp [A,B,C,D]
    · by_cases C : a+4=0 <;> by_cases D : a+6=0
      · exact (h2 (by linear_combination D - C)).elim
      all_goals simp [A,B,C,D]

private theorem survivors_card {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (n : ℕ) :
    survivors p n = p-(bad (6*(n:ZMod p))).card := by
  classical
  let e : ZMod p ≃ ZMod p := (Equiv.mulLeft₀ (6:ZMod p) (numeral_ne hp).2.2).trans
    (Equiv.addRight (-1))
  have H (x : ZMod p) : IsUnit (forms n x) ↔ e x ∉ bad (6*(n:ZMod p)) := by
    change IsUnit (forms n x) ↔ 6*x+(-1) ∉ bad (6*(n:ZMod p))
    rw [isUnit_iff_ne_zero]
    simp only [forms,mul_eq_zero,bad,Finset.mem_insert,Finset.mem_singleton,ne_eq]
    have H₁ : 6*x-1=0 ↔ 6*x+(-1)=0 := by ring_nf
    have H₂ : 6*x+1=0 ↔ 6*x+(-1)= -2 := by constructor <;> intro h <;> linear_combination h
    have H₃ : 6*((n:ZMod p)-x)+1=0 ↔ 6*x+(-1)=6*n := by constructor <;> intro h <;> linear_combination -h
    have H₄ : 6*((n:ZMod p)-x)+5=0 ↔ 6*x+(-1)=6*n+4 := by constructor <;> intro h <;> linear_combination -h
    tauto
  unfold survivors
  rw [Nat.card_congr (e.subtypeEquiv (q := fun t => t ∉ bad (6*(n:ZMod p))) H),Nat.card_eq_fintype_card,Fintype.card_subtype_compl,
    ZMod.card,Fintype.card_coe]

theorem prime_count {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (n : ℕ) :
    survivors p n = p - (if p ∣ n*(n+1)*(3*n+1)*(3*n+2) then 3 else 4) := by
  rw [survivors_card hp,bad_card hp]
  have ⟨h2,_,h6⟩ := numeral_ne hp
  have H : (6:ZMod p)*n=0 ∨ (6:ZMod p)*n+2=0 ∨ (6:ZMod p)*n+4=0 ∨ (6:ZMod p)*n+6=0 ↔
      p ∣ n*(n+1)*(3*n+1)*(3*n+2) := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [show (6:ZMod p)*n+2=2*(3*n+1) by ring,show (6:ZMod p)*n+4=2*(3*n+2) by ring,
      show (6:ZMod p)*n+6=6*(n+1) by ring]
    simp only [mul_eq_zero,h2,h6,false_or]
    tauto
  simp only [H]

/-- Closed local count, including the primes two and three. -/
private def localCount (p n : ℕ) : ℕ :=
  if p ≤ 3 then p else p-(if p ∣ n*(n+1)*(3*n+1)*(3*n+2) then 3 else 4)

private theorem count_all {p : ℕ} [NeZero p] (n : ℕ) (h : ∀ x : ZMod p, IsUnit (forms n x)) :
    survivors p n = p := by
  unfold survivors
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv h),Nat.card_eq_fintype_card,ZMod.card]

theorem local_count_eq {p : ℕ} (hp : p.Prime) (n : ℕ) : survivors p n = localCount p n := by
  by_cases hl : 5 ≤ p
  · let : Fact p.Prime := ⟨hp⟩
    simpa [localCount,show ¬p ≤ 3 by omega] using prime_count hl n
  · have low : p=2 ∨ p=3 := by
      have := hp.two_le
      have h4 : p≠4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
      omega
    rcases low with rfl | rfl
    · simp only [localCount,show 2 ≤ 3 by decide,if_true]
      apply count_all
      intro x
      rw [isUnit_iff_ne_zero]
      simp only [forms,show (6:ZMod 2)=0 by decide,zero_mul]
      decide
    · simp only [localCount,le_refl,if_true]
      apply count_all
      intro x
      rw [isUnit_iff_ne_zero]
      simp only [forms,show (6:ZMod 3)=0 by decide,zero_mul]
      decide

theorem squarefree_count (s : Finset ℕ) (n : ℕ) (h : ∀ p ∈ s, p.Prime) :
    survivors (∏ p ∈ s,p) n = ∏ p ∈ s,localCount p n := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact count_all n (fun x => by
      have : forms n x=1 := Subsingleton.elim _ _
      rw [this]; exact isUnit_one)
  | @insert p s hps ih =>
    have hp : p.Prime := h p (mem_insert_self _ _)
    have hs := fun q (hq : q ∈ s) => h q (mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s,q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      hp.coprime_iff_not_dvd.mpr fun d => hps (((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp d) ▸ hq)
    rw [prod_insert hps,prod_insert hps,survivors_mul n hcop,local_count_eq hp,ih hs]

/-- Normalized density relative to four independent coprimality conditions. -/
private noncomputable def factor (p n : ℕ) : ℚ := (p:ℚ)^3*(survivors p n:ℚ)/((p:ℚ)-1)^4

theorem small_factors (n : ℕ) : factor 2 n * factor 3 n = 81 := by
  rw [factor,factor,local_count_eq Nat.prime_two,local_count_eq Nat.prime_three]
  norm_num [localCount]

private theorem base_le_factor {p : ℕ} (hp : p.Prime) (hl : 5 ≤ p) (n : ℕ) :
    base p ≤ factor p n := by
  have h : 4 ≤ p := by omega
  have hcount : p-4 ≤ survivors p n := by
    rw [local_count_eq hp,localCount,if_neg (by omega : ¬p ≤ 3)]
    split <;> omega
  have hc : (p:ℚ)-4 ≤ (survivors p n:ℚ) := by
    have hq : ((p-4:ℕ):ℚ) ≤ (survivors p n:ℚ) := by exact_mod_cast hcount
    simpa only [Nat.cast_sub h,Nat.cast_ofNat] using hq
  unfold base factor
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity)

/-- The baseline over all integers is smaller than over any subset of primes. -/
theorem uniform_lower (s : Finset ℕ) (n : ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p) :
    (3/32:ℚ) ≤ ∏ p ∈ s,factor p n := by
  let N := s.sup id + 1
  let t := (range N).image fun k => k+5
  have hst : s ⊆ t := by
    intro p hp
    refine mem_image.mpr ⟨p-5,mem_range.mpr ?_,by have := (hs p hp).2; omega⟩
    have hu : p ≤ s.sup id := Finset.le_sup (f:=id) hp
    dsimp [N]; omega
  have ht : ∀ p ∈ t, 5 ≤ p := by
    intro p hp
    obtain ⟨k,_,rfl⟩ := mem_image.mp hp
    omega
  calc
    (3/32:ℚ) ≤ ∏ k ∈ range N,base (k+5) := baseline_lower N
    _ = ∏ p ∈ t,base p := by
      rw [show t = (range N).image (fun k => k+5) from rfl,prod_image (by intro a _ b _ he; exact Nat.add_right_cancel he)]
    _ ≤ ∏ p ∈ s,base p := prod_le_prod_of_subset_of_le_one hst
      (fun p hp => base_nonneg (ht p hp)) (fun p hp _ => base_le_one (ht p hp))
    _ ≤ ∏ p ∈ s,factor p n := prod_le_prod (fun p hp => base_nonneg (hs p hp).2)
      (fun p hp => base_le_factor (hs p hp).1 (hs p hp).2 n)

/-- Exceptional primes have exactly one extra admissible class. -/
theorem factor_formula {p : ℕ} (hp : p.Prime) (hl : 5 ≤ p) (n : ℕ) :
    factor p n = if p ∣ n*(n+1)*(3*n+1)*(3*n+2) then
      base p * (((p:ℚ)-3)/((p:ℚ)-4)) else base p := by
  unfold factor base
  rw [local_count_eq hp,localCount,if_neg (by omega : ¬p ≤ 3)]
  have h : (5:ℚ) ≤ p := by exact_mod_cast hl
  have dn : (p:ℚ)-4 ≠ 0 := by linarith
  have dn' : (p:ℚ)-1 ≠ 0 := by linarith
  split
  · simp only [Nat.cast_sub (by omega : 3 ≤ p),Nat.cast_ofNat]
    field_simp
  · simp only [Nat.cast_sub (by omega : 4 ≤ p),Nat.cast_ofNat]

theorem full_normalized_lower (s : Finset ℕ) (n : ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p) :
    (243/32:ℚ) ≤ factor 2 n * factor 3 n * ∏ p ∈ s,factor p n := by
  rw [small_factors]
  linarith only [uniform_lower s n hs]

/-- Primes needed to detect every composite among the four positive values. -/
private def sievePrimes (n : ℕ) : Finset ℕ := (range ((6*n+5).sqrt+1)).filter Nat.Prime
private def modulus (n : ℕ) : ℕ := ∏ p ∈ sievePrimes n,p

private theorem mem_primes {p n : ℕ} :
    p ∈ sievePrimes n ↔ p.Prime ∧ p ≤ (6*n+5).sqrt := by
  simp [sievePrimes,and_comm]

private theorem modulus_pos (n : ℕ) : 0 < modulus n :=
  Finset.prod_pos (fun _ hp => (mem_primes.mp hp).1.pos)

private def values (x y : ℕ) := (6*x-1)*(6*x+1)*(6*y+1)*(6*y+5)

private theorem forms_cast {x y n : ℕ} (hx : 0 < x) (h : x+y=n) (m : ℕ) :
    forms n (x:ZMod m) = (values x y:ℕ) := by
  subst n
  simp [forms,values,Nat.cast_sub (show 1 ≤ 6*x by omega)]

/-- Equality with the test prime is allowed, so small prime values survive. -/
private def passes (n q : ℕ) : Prop := ∀ p ∈ sievePrimes n, p ∣ q → p=q

private theorem passes_iff {n q : ℕ} (h2 : 2 ≤ q) (hq : q ≤ 6*n+5) : passes n q ↔ q.Prime := by
  constructor
  · intro h
    by_contra np
    have hsmall : q.minFac ≤ (6*n+5).sqrt :=
      Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) np).trans hq)
    have he := h q.minFac (mem_primes.mpr ⟨Nat.minFac_prime (by omega),hsmall⟩) (Nat.minFac_dvd q)
    have := (Nat.not_prime_iff_minFac_lt h2).mp np
    omega
  · intro prime p hp hd
    exact ((Nat.dvd_prime prime).mp hd).resolve_left (mem_primes.mp hp).1.ne_one

private def fourPass (n x y : ℕ) : Prop :=
  passes n (6*x-1) ∧ passes n (6*x+1) ∧ passes n (6*y+1) ∧ passes n (6*y+5)

private theorem fourPass_iff {n x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : x+y=n) :
    fourPass n x y ↔ (6*x-1).Prime ∧ (6*x+1).Prime ∧ (6*y+1).Prime ∧ (6*y+5).Prime := by
  unfold fourPass
  rw [passes_iff (by omega) (by omega),passes_iff (by omega) (by omega),
    passes_iff (by omega) (by omega),passes_iff (by omega) (by omega)]

private theorem pass_of_unit {n x y : ℕ} (hx : 0 < x) (h : x+y=n)
    (unit : IsUnit (forms n (x:ZMod (modulus n)))) : fourPass n x y := by
  rw [forms_cast hx h,ZMod.isUnit_iff_coprime] at unit
  have clean (q : ℕ) (d : q ∣ values x y) : passes n q := by
    intro p hp hpq
    have cop := Nat.coprime_prod_right_iff.mp unit p hp
    exact False.elim ((mem_primes.mp hp).1.coprime_iff_not_dvd.mp cop.symm (hpq.trans d))
  unfold fourPass
  have d1 : 6*x-1 ∣ values x y := by unfold values; exact ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have d2 : 6*x+1 ∣ values x y := by unfold values; exact ((dvd_mul_left _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have d3 : 6*y+1 ∣ values x y := by unfold values; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  exact ⟨clean _ d1,clean _ d2,clean _ d3,clean _ (dvd_mul_left _ _)⟩

/-- Complete-period survivors that have no representative in the actual
interval 1 ≤ x < n. The definition also covers moduli smaller than n. -/
private noncomputable def missed (m n : ℕ) : ℕ :=
  Nat.card {u : {t : ZMod m // IsUnit (forms n t)} //
    ¬ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y=n ∧ (x:ZMod m)=u.val}

private theorem missed_lt {m n : ℕ} [NeZero m] :
    missed m n < survivors m n ↔
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y=n ∧ IsUnit (forms n (x:ZMod m)) := by
  classical
  unfold missed survivors
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  constructor
  · intro strict
    by_contra none
    have all (u : {t : ZMod m // IsUnit (forms n t)}) :
        ¬ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y=n ∧ (x:ZMod m)=u.val := by
      rintro ⟨x,y,hx,hy,eq,rep⟩
      exact none ⟨x,y,hx,hy,eq,rep ▸ u.property⟩
    have same := Fintype.card_congr (Equiv.subtypeUnivEquiv all)
    omega
  · rintro ⟨x,y,hx,hy,h,unit⟩
    exact Fintype.card_subtype_lt (x := ⟨(x:ZMod m),unit⟩) (fun no => no ⟨x,y,hx,hy,h,rfl⟩)

/-- Exact complete-period counts and a positive, n-independent normalized bound. -/
def H1 : Prop := (∀ n : ℕ, survivors (modulus n) n = ∏ p ∈ sievePrimes n,localCount p n) ∧
  ∀ n (s : Finset ℕ), (∀ p ∈ s, p.Prime ∧ 5 ≤ p) → (3/32:ℚ) ≤ ∏ p ∈ s,factor p n

theorem H1_holds : H1 :=
  ⟨fun n => squarefree_count _ n (fun _ hp => (mem_primes.mp hp).1), fun n s => uniform_lower s n⟩

/-- A short interval reaches a coprime class, or contains a valid candidate
with one of the four values equal to a sieving prime. -/
def H2 : Prop := ∀ n : ℕ, 1 < n →
  missed (modulus n) n < ∏ p ∈ sievePrimes n,localCount p n ∨
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y=n ∧ ¬ (values x y).Coprime (modulus n) ∧ fourPass n x y

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a187757.main := by
  intro counted h2 n hn
  let : NeZero (modulus n) := ⟨(modulus_pos n).ne'⟩
  rcases h2 n hn with short | ⟨x,y,hx,hy,h,_,pass⟩
  · rw [← counted.1 n] at short
    obtain ⟨x,y,hx,hy,h,unit⟩ := missed_lt.mp short
    exact ⟨x,y,hx,hy,h,(fourPass_iff hx hy h).mp (pass_of_unit hx h unit)⟩
  · exact ⟨x,y,hx,hy,h,(fourPass_iff hx hy h).mp pass⟩

theorem equivalent : H2 ↔ type_of% @OMA.S_oeis_a187757.main := by
  refine ⟨main H1_holds,?_⟩
  intro rep n hn
  obtain ⟨x,y,hx,hy,h,prime⟩ := rep n hn
  let : NeZero (modulus n) := ⟨(modulus_pos n).ne'⟩
  by_cases cop : (values x y).Coprime (modulus n)
  · left
    rw [← H1_holds.1 n]
    apply missed_lt.mpr
    exact ⟨x,y,hx,hy,h,by rw [forms_cast hx h,ZMod.isUnit_iff_coprime]; exact cop⟩
  · exact Or.inr ⟨x,y,hx,hy,h,cop,(fourPass_iff hx hy h).mpr prime⟩

end OMA.R_oeis_a187757_R2

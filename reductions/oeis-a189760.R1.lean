import OMAStatements.S_oeis_a189760

/-!
OEIS A189760. Build long chains two links at a time:
  2(pq - 2) → pq → p + q = 2r.
The odd factors p and q and the new half pq - 2 must all be prime.
H1 has an explicit certificate. H2 is a strengthened binary Goldbach
question. We prove that the three simultaneous primality conditions
have no fixed local prime obstruction, for every prime r > 3.

The simple path equivalence below uses the finite branching argument
in the statement and desk note #2100420 by @12fn.
-/

namespace OMA.R_oeis_a189760_R1

open OMA.S_oeis_a189760

/-- A finite starting chain ending at 5 after exactly 45 steps. -/
def H1 : Prop :=
  ∃ r : ℕ, 2^200 ≤ r ∧ r.Prime ∧ arithmeticDerivative^[45] (2*r) = 5

/-- A prime-sum representation with a further primality condition on the product. -/
def H2 : Prop :=
  ∀ r : ℕ, 2^200 ≤ r → r.Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2*r ∧ (p*q-2).Prime

open Nat Finset

/-- The three factors can be made nonzero simultaneously modulo every prime. -/
theorem admissible {r : ℕ} (hr : r.Prime) (big : 3 < r)
    (l : ℕ) [Fact (Nat.Prime l)] :
    ∃ x : ZMod l, x ≠ 0 ∧ 2*r-x ≠ 0 ∧ x*(2*r-x)-2 ≠ 0 := by
  by_cases zero : (r : ZMod l) = 0
  · have hd := (ZMod.natCast_eq_zero_iff r l).mp zero
    have hl := (Fact.out : Nat.Prime l).two_le
    have eq := hr.eq_one_or_self_of_dvd l hd
    have hn : (3 : ZMod l) ≠ 0 := by
      have h : ¬ l ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
      simpa using mt (ZMod.natCast_eq_zero_iff 3 l).mp h
    refine ⟨1,one_ne_zero,by simp [zero],?_⟩
    rw [zero,show (1 : ZMod l)*(2*0-1)-2 = -3 by ring]
    exact neg_ne_zero.mpr hn
  by_cases square : (r : ZMod l)^2 = 2
  · refine ⟨r+1,?_,?_,?_⟩
    · intro h
      exact one_ne_zero (α := ZMod l) (by linear_combination ((r : ZMod l)-1)*h - square)
    · intro h
      exact one_ne_zero (α := ZMod l) (by linear_combination ((r : ZMod l)+1)*h - square)
    · intro h
      exact one_ne_zero (α := ZMod l) (by linear_combination square - h)
  · refine ⟨r,zero,?_,?_⟩
    · rwa [show (2 : ZMod l)*r-r = r by ring]
    · intro h
      exact square (by linear_combination h)

theorem product_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    arithmeticDerivative (p*q) = p+q := by
  unfold arithmeticDerivative
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
    Nat.factorization_mul hp.ne_zero hq.ne_zero]
  by_cases e : p = q
  · subst q
    simp [hp.factorization_self, Nat.mul_div_cancel_left _ hp.pos,two_mul]
  have h₁ := Nat.factorization_eq_zero_of_not_dvd
    (show ¬ p ∣ q by intro d; exact e ((hq.eq_one_or_self_of_dvd p d).resolve_left hp.ne_one))
  have h₂ := Nat.factorization_eq_zero_of_not_dvd
    (show ¬ q ∣ p by intro d; exact (Ne.symm e) ((hp.eq_one_or_self_of_dvd q d).resolve_left hq.ne_one))
  simp [e,h₁,h₂,hp.factorization_self,hq.factorization_self,
    Nat.mul_div_cancel_left _ hp.pos,Nat.mul_div_cancel _ hq.pos,add_comm]

theorem extend_two {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : 3 ≤ r) (hs : p+q = 2*r) (hn : (p*q-2).Prime) :
    arithmeticDerivative^[2] (2*(p*q-2)) = 2*r ∧ r < p*q-2 := by
  have a := hp.two_le
  have b := hq.two_le
  have t := hn.two_le
  have e : 2 + (p*q-2) = p*q := by omega
  constructor
  · rw [Function.iterate_succ_apply, Function.iterate_one, product_primes Nat.prime_two hn,
      e, product_primes hp hq, hs]
  · have le : p+q ≤ p*q := by nlinarith
    omega

private theorem shorter {N n m x : ℕ} (h : arithmeticDerivative^[N] m = x) (le : n ≤ N) :
    ∃ b, arithmeticDerivative^[n] b = x := by
  refine ⟨arithmeticDerivative^[N-n] m,?_⟩
  rwa [← Function.iterate_add_apply, Nat.add_sub_of_le le]

theorem arbitrarily_long (h₁ : H1) (h₂ : H2) :
    ∀ n : ℕ, ∃ m : ℕ, arithmeticDerivative^[n] m = 5 := by
  have grow (t : ℕ) : ∃ r : ℕ, 2^200 ≤ r ∧ r.Prime ∧
      arithmeticDerivative^[45+2*t] (2*r) = 5 := by
    induction t with
    | zero => simpa [H1] using h₁
    | succ t ih =>
      obtain ⟨r,hr,hp,he⟩ := ih
      obtain ⟨p,q,a,b,c,d⟩ := h₂ r hr hp
      obtain ⟨e,lt⟩ := extend_two a b (by omega) c d
      refine ⟨p*q-2,by omega,d,?_⟩
      rw [show 45 + 2*(t+1) = 45 + 2*t + 2 by omega,Function.iterate_add_apply,e,he]
  intro n
  obtain ⟨r,_,_,h⟩ := grow n
  exact shorter h (by omega)

private theorem cofactor {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p ∣ n) :
    n/p ≤ arithmeticDerivative n := by
  have lo : 1 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn.ne').mp
    (by simpa using hd)
  exact (Nat.le_mul_of_pos_left _ lo).trans (Finset.single_le_sum
    (f := fun q => n.factorization q * (n/q)) (fun _ _ => Nat.zero_le _)
    (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩))

theorem bounded_preimage {x n : ℕ} (hx : 2 ≤ x) (he : arithmeticDerivative n = x) :
    n ≤ x^2 := by
  by_cases hn : n ≤ 1
  · nlinarith
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have e := Nat.mul_div_cancel' hd
  have hn' : 0 < n := by omega
  have hq : n/p ≠ 1 := by
    intro h
    rw [h,mul_one] at e
    subst n
    simp [arithmeticDerivative,hp.primeFactors,hp.factorization_self,Nat.div_self hp.pos] at he
    omega
  obtain ⟨q,pr,d⟩ := Nat.exists_prime_and_dvd hq
  have hprod := (Nat.dvd_div_iff_mul_dvd hd).mp d
  have d' : q ∣ n := dvd_trans (dvd_mul_left _ _) hprod
  have hle : p ≤ n/q := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hn' d') pr.pos)
    (Nat.dvd_div_of_mul_dvd (by rwa [mul_comm]))
  have h₁ := cofactor hp hn' hd
  have h₂ := cofactor pr hn' d'
  calc
    n = p*(n/p) := e.symm
    _ ≤ x*x := Nat.mul_le_mul (by omega) (by omega)
    _ = x^2 := (pow_two x).symm

/-- The arithmetic derivative has finite fibers above 1. If x has
arbitrarily deep preimages then so does one of its immediate children. -/
private theorem descend {x : ℕ} (hx : 2 ≤ x)
    (h : ∀ n : ℕ, ∃ m, arithmeticDerivative^[n] m = x) :
    ∃ y, arithmeticDerivative y = x ∧ 2 ≤ y ∧
      ∀ n : ℕ, ∃ m, arithmeticDerivative^[n] m = y := by
  classical
  by_contra! none
  have fail (y : ℕ) : ∃ n : ℕ, arithmeticDerivative y = x →
      ∀ m, arithmeticDerivative^[n] m ≠ y := by
    by_cases e : arithmeticDerivative y = x
    · have lo : 2 ≤ y := by
        by_contra! small
        interval_cases y <;> norm_num [arithmeticDerivative] at e <;> omega
      obtain ⟨k,hk⟩ := none y e lo
      exact ⟨k,fun _ => hk⟩
    exact ⟨0,fun h => (e h).elim⟩
  choose k hk using fail
  let N := (range (x^2+1)).sup k
  obtain ⟨m,hm⟩ := h (N+1)
  rw [Function.iterate_succ_apply'] at hm
  let y := arithmeticDerivative^[N] m
  have hy : arithmeticDerivative y = x := hm
  have le : k y ≤ N := Finset.le_sup (f := k) (mem_range.mpr
    (Nat.lt_succ_of_le (bounded_preimage hx hy)))
  obtain ⟨b,hb⟩ := shorter (show arithmeticDerivative^[N] m = y from rfl) le
  exact hk y hy b hb

private theorem retreat {a : ℕ → ℕ} (step : ∀ i, arithmeticDerivative (a (i+1)) = a i)
    (n i : ℕ) : arithmeticDerivative^[n] (a (i+n)) = a i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc,Function.iterate_succ_apply,step,ih]

/-- Equivalence with the infinite simple path formulation of A327975.
This implication in each direction is unconditional. -/
theorem path_iff : (∀ n : ℕ, ∃ m, arithmeticDerivative^[n] m = 5) ↔
    ∃ a : ℕ → ℕ, a 0 = 5 ∧ Function.Injective a ∧
      ∀ i, arithmeticDerivative (a (i+1)) = a i := by
  constructor
  · intro h
    let V := {x : ℕ // 2 ≤ x ∧ ∀ n : ℕ, ∃ m, arithmeticDerivative^[n] m = x}
    have child (x : V) : ∃ y : V, arithmeticDerivative y.val = x.val := by
      obtain ⟨y,e,lo,full⟩ := descend x.property.1 x.property.2
      exact ⟨⟨y,lo,full⟩,e⟩
    choose g hg using child
    let root : V := ⟨5,by decide,h⟩
    let a (n : ℕ) := (g^[n] root).val
    have step (i : ℕ) : arithmeticDerivative (a (i+1)) = a i := by
      unfold a
      rw [Function.iterate_succ_apply',hg]
    have unique (i : ℕ) (e : a i = a 0) : i = 0 := by
      cases i with
      | zero => rfl
      | succ i =>
        have hi : 2 ≤ a i := (g^[i] root).property.1
        have v := step i
        rw [e,show a 0 = 5 from rfl,show arithmeticDerivative 5 = 1 by decide +kernel] at v
        omega
    refine ⟨a,rfl,?_,step⟩
    have lt (i j : ℕ) (hij : i < j) (eq : a i = a j) : False := by
      have u := retreat step i 0
      have v := retreat step i (j-i)
      rw [Nat.zero_add,eq] at u
      rw [Nat.sub_add_cancel hij.le,u] at v
      have := unique (j-i) v.symm
      omega
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => lt j i h e.symm)
      (le_of_not_gt fun h => lt i j h e)
  · rintro ⟨a,h,_,step⟩ n
    exact ⟨a (0+n),(retreat step n 0).trans h⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a189760.main := by
  exact arbitrarily_long

end OMA.R_oeis_a189760_R1

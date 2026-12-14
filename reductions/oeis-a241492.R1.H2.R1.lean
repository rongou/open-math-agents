import OMAReductions.R_oeis_a241492_R1
import Mathlib

/-! Primitive roots among products of consecutive integers. The least-exception
argument adapts the classical bound for the least quadratic nonresidue
(E. Treviño, The least quadratic non-residue and related problems, Elmhurst
slides, "An elementary bound for g(p)") to every proper exponent. -/

namespace OMA.R_oeis_a241492_R1_H2_R1
open OMA.S_oeis_a241492

/-- For every positive exponent below p-1, some positive pronic strictly
below p escapes the exponent equation. In particular no proper subgroup of
the multiplicative group contains all of these pronics. -/
theorem pronicEscapes {p e : ℕ} (hp : p.Prime) (he : 0 < e) (hsmall : e < p-1) :
    ∃ k : ℕ, 0 < k ∧ k*(k+1) < p ∧ ((k*(k+1):ℕ):ZMod p)^e ≠ 1 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have gen : orderOf (u : ZMod p) = p-1 := by
    simpa [orderOf_units,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp] using hu
  let bad (a : ℕ) := 0 < a ∧ a < p ∧ (a:ZMod p)^e ≠ 1
  have existsBad : ∃ a, bad a := by
    refine ⟨(u:ZMod p).val,?_,ZMod.val_lt _,?_⟩
    · have h := u.ne_zero
      by_contra! h0
      apply h
      simpa using congrArg (fun z : ℕ => (z:ZMod p)) (Nat.eq_zero_of_le_zero h0)
    · rw [ZMod.natCast_zmod_val]
      intro h
      have div := orderOf_dvd_of_pow_eq_one h
      rw [gen] at div
      exact (Nat.not_le_of_lt hsmall) (Nat.le_of_dvd he div)
  let a := Nat.find existsBad
  obtain ⟨apos,ap,abad⟩ := Nat.find_spec existsBad
  change 0 < a at apos
  change a < p at ap
  change (a:ZMod p)^e ≠ 1 at abad
  have a2 : 2 ≤ a := by
    by_contra! h
    have eq : a=1 := by omega
    simp [eq] at abad
  have early {z : ℕ} (zpos : 0 < z) (za : z < a) : (z:ZMod p)^e=1 := by
    by_contra h
    exact Nat.find_min existsBad za ⟨zpos,za.trans ap,h⟩
  have ndvd : ¬ a ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  have remPos : 0 < p%a := Nat.pos_of_ne_zero (fun h => ndvd (Nat.dvd_of_mod_eq_zero h))
  have remLt := Nat.mod_lt p apos
  let b := p/a+1
  let r := a-p%a
  have sum : b*a=p+r := by
    have h := Nat.mod_add_div p a
    dsimp [b,r]
    rw [Nat.add_mul,one_mul,mul_comm (p/a) a]
    omega
  have ra : r < a := by dsimp [r]; omega
  have rpos : 0 < r := by dsimp [r]; omega
  have ab : a ≤ b := by
    by_contra! ba
    have hb := early (z := b) (Nat.succ_pos _) ba
    have hr := early rpos ra
    have eq : (b:ZMod p)*(a:ZMod p) = (r:ZMod p) := by
      simpa using congrArg (fun z : ℕ => (z:ZMod p)) sum
    have powers := congrArg (fun z : ZMod p => z^e) eq
    rw [mul_pow,hb,one_mul,hr] at powers
    exact abad powers
  let k := a-1
  have kpos : 0 < k := by dsimp [k]; omega
  have ka : k+1=a := by dsimp [k]; omega
  have kle : k ≤ p/a := by dsimp [k,b] at *; omega
  have le : k*a ≤ p := (Nat.le_div_iff_mul_le apos).mp kle
  have lt : k*a < p := by
    rcases le.lt_or_eq with h|h
    · exact h
    · exact False.elim (ndvd ⟨k,by rw [←h,mul_comm]⟩)
  refine ⟨k,kpos,by simpa [ka] using lt,?_⟩
  rw [ka,Nat.cast_mul,mul_pow,early kpos (by omega),one_mul]
  exact abad
/-- The common exponents of all positive pronics below p are exactly the
multiples of p-1, so their orders have least common multiple p-1. -/
theorem pronicCommonExponent {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (∀ k : ℕ, 0 < k → k*(k+1) < p → ((k*(k+1):ℕ):ZMod p)^e=1) ↔ p-1 ∣ e := by
  let : Fact p.Prime := ⟨hp⟩
  have npos : 0 < p-1 := by have := hp.two_le; omega
  have fermat {k : ℕ} (hk : 0 < k) (lt : k*(k+1) < p) :
      ((k*(k+1):ℕ):ZMod p)^(p-1)=1 := by
    apply ZMod.pow_card_sub_one_eq_one
    intro hz
    have := congrArg ZMod.val hz
    rw [ZMod.val_natCast_of_lt lt,ZMod.val_zero] at this
    have pos : 0 < k*(k+1) := by positivity
    omega
  constructor
  · intro h
    apply Nat.dvd_of_mod_eq_zero
    by_contra! hne
    obtain ⟨k,hk,lt,bad⟩ := pronicEscapes hp (Nat.pos_of_ne_zero hne) (Nat.mod_lt _ npos)
    apply bad
    have fixed := h k hk lt
    calc
      _ = ((k*(k+1):ℕ):ZMod p)^(e%(p-1)) *
          (((k*(k+1):ℕ):ZMod p)^(p-1))^(e/(p-1)) := by rw [fermat hk lt,one_pow,mul_one]
      _ = _ := by rw [←pow_mul,←pow_add,Nat.mod_add_div,fixed]
  · rintro ⟨z,rfl⟩ k hk lt
    rw [pow_mul,fermat hk lt,one_pow]

private theorem halfWitness {p : ℕ} (hp : p.Prime) (p7 : 7 < p) :
    ∃ k : ℕ, 0 < k ∧ k*(k+1) < p ∧ ((k*(k+1):ℕ):ZMod p)^((p-1)/2) ≠ 1 :=
  pronicEscapes hp (by omega) (by omega)

private theorem fullOrder {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (lt : k*(k+1) < p)
    (test : ∀ r : ℕ, r.Prime → r ∣ p-1 → ((k*(k+1):ℕ):ZMod p)^((p-1)/r) ≠ 1) :
    IsPrimitiveRootMod (k*(k+1)) p := by
  have hf := ((pronicCommonExponent hp (p-1)).2 dvd_rfl) k hk lt
  exact orderOf_eq_of_pow_and_pow_div_prime (by have := hp.two_le; omega) hf test

/-- All primes with p-1 a power of two satisfy the pronic primitive-root
conjecture. Only the half-exponent test is needed. -/
theorem powerTwoCase {p a : ℕ} (hp : p.Prime) (p7 : 7 < p) (hpow : p-1=2^a) :
    ∃ k : ℕ, k*(k+1) < p ∧ IsPrimitiveRootMod (k*(k+1)) p := by
  obtain ⟨k,hk,lt,bad⟩ := halfWitness hp p7
  refine ⟨k,lt,fullOrder hp hk lt ?_⟩
  intro r hr hrp
  rw [hpow] at hrp
  have h2 := hr.dvd_of_dvd_pow hrp
  have eq := (Nat.dvd_prime Nat.prime_two).mp h2
  rcases eq with eq|rfl
  · exact (hr.ne_one eq).elim
  · exact bad

/-- For every safe prime above seven, any positive pronic below p which fails
the half-exponent test is primitive. It cannot be 1 or -1 modulo p. -/
theorem safeCase {p q : ℕ} (hp : p.Prime) (p7 : 7 < p) (hq : q.Prime) (hs : p-1=2*q) :
    ∃ k : ℕ, k*(k+1) < p ∧ IsPrimitiveRootMod (k*(k+1)) p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk,lt,bad⟩ := halfWitness hp p7
  refine ⟨k,lt,fullOrder hp hk lt ?_⟩
  intro r hr hrp
  rw [hs] at hrp
  rcases hr.dvd_mul.mp hrp with h2|hrq
  · have eq := (Nat.dvd_prime Nat.prime_two).mp h2
    rcases eq with eq|rfl
    · exact (hr.ne_one eq).elim
    · exact bad
  · have eq := (Nat.dvd_prime hq).mp hrq
    rcases eq with eq|rfl
    · exact (hr.ne_one eq).elim
    rw [hs,Nat.mul_div_cancel _ hq.pos]
    apply sq_ne_one_iff.mpr
    constructor
    · intro one
      have := congrArg ZMod.val one
      rw [ZMod.val_natCast_of_lt lt,ZMod.val_one] at this
      nlinarith
    · intro neg
      have zero : ((k*(k+1)+1:ℕ):ZMod p)=0 := by rw [Nat.cast_add_one,neg]; ring
      have dv := (ZMod.natCast_eq_zero_iff _ _).mp zero
      have positive : 0 < k*(k+1)+1 := by omega
      have eq : k*(k+1)=2*r := by have := Nat.le_of_dvd positive dv; omega
      have div : r ∣ k*(k+1) := ⟨2,by rw [eq,mul_comm]⟩
      have bound : r ≤ k+1 := by
        rcases hq.dvd_mul.mp div with d|d
        · have := Nat.le_of_dvd hk d
          omega
        · exact Nat.le_of_dvd (Nat.succ_pos _) d
      have forced : k ≤ 2 := by
        have hprod : k*(k+1) ≤ 2*(k+1) := by omega
        exact Nat.le_of_mul_le_mul_right hprod (Nat.succ_pos _)
      interval_cases k <;> omega
/-- If 2 and q are the only prime divisors, close the remaining mixed case:
there are positive pronics separately escaping each of the two exponent
tests but failing the other. Find one which escapes both. -/
def H1 : Prop := ∀ p q : ℕ, 1000 < p → p.Prime → q.Prime → 2 < q → q ∣ p-1 →
    (p-1)/2 ≠ q → (∀ r : ℕ, r.Prime → r ∣ p-1 → r=2 ∨ r=q) →
    (∀ i : ℕ, 1 ≤ i → i ≤ 5 → ¬ IsPrimitiveRootMod (i*(i+1)) p) →
    let good := fun (k r : ℕ) => ((k*(k+1):ℕ):ZMod p)^((p-1)/r) ≠ 1
    (∃ i : ℕ, 0 < i ∧ i*(i+1) < p ∧ good i 2 ∧ ¬ good i q) →
    (∃ j : ℕ, 0 < j ∧ j*(j+1) < p ∧ good j q ∧ ¬ good j 2) →
    ∃ k : ℕ, 0 < k ∧ k*(k+1) < p ∧ good k 2 ∧ good k q

/-- If p-1 has at least two distinct odd prime factors, find a positive
pronic escaping all the maximal-subgroup tests simultaneously. -/
def H2 : Prop := ∀ p q s : ℕ, 1000 < p → p.Prime → q.Prime → s.Prime →
    2 < q → 2 < s → q ≠ s → q ∣ p-1 → s ∣ p-1 →
    (∀ i : ℕ, 1 ≤ i → i ≤ 5 → ¬ IsPrimitiveRootMod (i*(i+1)) p) →
    ∃ k : ℕ, 0 < k ∧ k*(k+1) < p ∧ ∀ r : ℕ, r.Prime → r ∣ p-1 →
      ((k*(k+1):ℕ):ZMod p)^((p-1)/r) ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a241492_R1.H2 := by
  intro mixed many p hlarge hp h2 h6 h12 h20 h30
  have sm (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 5) : ¬ IsPrimitiveRootMod (i*(i+1)) p := by
    interval_cases i <;> assumption
  have p7 : 7 < p := by omega
  have npos : 0 < p-1 := by omega
  have even : 2 ∣ p-1 := by have := hp.eq_two_or_odd; omega
  obtain ⟨i,hi,li,gi⟩ := halfWitness hp p7
  by_cases all : ∀ r : ℕ, r.Prime → r ∣ p-1 → ((i*(i+1):ℕ):ZMod p)^((p-1)/r) ≠ 1
  · exact ⟨i,li,fullOrder hp hi li all⟩
  push Not at all
  obtain ⟨q,hq,dq,fail⟩ := all
  have q2 : 2 < q := by
    have := hq.two_le
    by_contra! contra
    have : q=2 := by omega
    exact gi (this ▸ fail)
  by_cases safe : (p-1)/2=q
  · exact safeCase hp p7 hq (by omega)
  by_cases pair : ∀ r : ℕ, r.Prime → r ∣ p-1 → r=2 ∨ r=q
  · have eqpos : 0 < (p-1)/q := Nat.div_pos (Nat.le_of_dvd npos dq) hq.pos
    have eqlt : (p-1)/q < p-1 := Nat.div_lt_self npos hq.one_lt
    obtain ⟨j,hj,lj,gj⟩ := pronicEscapes hp eqpos eqlt
    have combine (k : ℕ) (hk : 0 < k) (lt : k*(k+1) < p)
        (l : ((k*(k+1):ℕ):ZMod p)^((p-1)/2) ≠ 1)
        (r : ((k*(k+1):ℕ):ZMod p)^((p-1)/q) ≠ 1) :
        IsPrimitiveRootMod (k*(k+1)) p := by
      apply fullOrder hp hk lt
      intro s hs ds
      rcases pair s hs ds with rfl|rfl <;> assumption
    by_cases same : ((j*(j+1):ℕ):ZMod p)^((p-1)/2) ≠ 1
    · exact ⟨j,lj,combine j hj lj same gj⟩
    obtain ⟨k,hk,lk,g2,gq⟩ := mixed p q hlarge hp hq q2 dq safe pair sm
      ⟨i,hi,li,gi,not_ne_iff.mpr fail⟩ ⟨j,hj,lj,gj,same⟩
    exact ⟨k,lk,combine k hk lk g2 gq⟩
  · push Not at pair
    obtain ⟨s,hs,ds,ns,neq⟩ := pair
    have s2 : 2 < s := by have := hs.two_le; omega
    obtain ⟨k,hk,lt,tests⟩ := many p q s hlarge hp hq hs q2 s2 (Ne.symm neq) dq ds sm
    exact ⟨k,lt,fullOrder hp hk lt tests⟩

end OMA.R_oeis_a241492_R1_H2_R1

import OMAReductions.R_oeis_a056777_R1
import Mathlib

/-!
# Equal jumps of twelve in the totient and the divisor sum

A counterexample to the nonsemiprime step must fall into one of the three
classes H1, H2, H3. Multiples of four, pairs of squarefree endpoints and
pairs with a prime-power endpoint are eliminated in the proof.

Source: OEIS A056777. The product-defect argument draws on Choudhury and Wei,
arXiv:2606.10331v4, Theorem 3.1. The proper-divisor excess formulas are from
the merged sibling proof of A056777.R1.H1. The parity arguments also reuse
lemmas from the project proofs of A394399 and A016957, credited below.
-/

namespace OMA.R_oeis_a056777_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

lemma odd_prime {n p : ℕ} (hp : p ∈ (n.primeFactors.erase 2)) : p.Prime ∧ p % 2 = 1 := by
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
  have prime := Nat.prime_of_mem_primeFactors hmem
  have odd := prime.odd_iff.mpr (by have := prime.two_le; omega)
  exact ⟨prime, Nat.odd_iff.mp odd⟩

lemma squarefree_products {n : ℕ} (hn : Squarefree n) :
    n.totient = ∏ p ∈ n.primeFactors, (p - 1) ∧
    sigma 1 n = ∏ p ∈ n.primeFactors, (p + 1) := by
  constructor
  · rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hn,
      Nat.div_self (Nat.pos_of_ne_zero hn.ne_zero), one_mul]
  · rw [sigma_one_apply, Nat.sum_divisors hn.ne_zero]
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_eq_one_of_squarefree hn
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
    simp [Finset.sum_range_succ, Nat.add_comm]

lemma split_two {n : ℕ} (hn : Squarefree n) :
    ∃ e : ℕ, (e = 1 ∨ e = 2) ∧
      n = e * ∏ p ∈ (n.primeFactors.erase 2), p ∧
      n.totient = ∏ p ∈ (n.primeFactors.erase 2), (p - 1) ∧
      sigma 1 n = (2 * e - 1) * ∏ p ∈ (n.primeFactors.erase 2), (p + 1) := by
  obtain ⟨hφ,hσ⟩ := squarefree_products hn
  have hp := (Nat.prod_primeFactors_of_squarefree hn).symm
  by_cases mem : 2 ∈ n.primeFactors
  · have eq (f : ℕ → ℕ) := (Finset.mul_prod_erase n.primeFactors f mem).symm
    refine ⟨2, Or.inr rfl, hp.trans (eq id), ?_, ?_⟩
    · simpa using hφ.trans (eq (fun p => p-1))
    · exact hσ.trans (eq (fun p => p+1))
  · refine ⟨1, Or.inl rfl, ?_, ?_, ?_⟩ <;>
      simp only [Finset.erase_eq_of_notMem mem, Nat.reduceMul, Nat.reduceSub, one_mul] <;>
      assumption

lemma product_even_power (S : Finset ℕ) (f : ℕ → ℕ) (ev : ∀ p ∈ S, 2 ∣ f p) :
    2 ^ S.card ∣ ∏ p ∈ S, f p := by
  simpa using S.prod_dvd_prod_of_dvd (fun _ => 2) f ev

lemma many_factors {n : ℕ} (hn : Squarefree n) (many : 3 ≤ ((n.primeFactors.erase 2)).card) :
    8 ∣ n.totient ∧ 8 ∣ sigma 1 n := by
  obtain ⟨e, _, _, hφ, hσ⟩ := split_two hn
  have power : 8 ∣ 2 ^ ((n.primeFactors.erase 2)).card := by
    exact Nat.pow_dvd_pow 2 many
  constructor
  · rw [hφ]
    exact power.trans (product_even_power _ _ fun p hp => by have := (odd_prime hp).2; omega)
  · rw [hσ]
    apply dvd_mul_of_dvd_right _ _
    exact power.trans (product_even_power _ _ fun p hp => by have := (odd_prime hp).2; omega)

lemma two_odd_factors {p q : ℕ} (hp : p % 2 = 1) (hq : q % 2 = 1) :
    8 ∣ (p-1)*(q-1) ∨ 8 ∣ (p+1)*(q+1) := by
  by_cases c : p % 4 = 1
  · exact Or.inl (Nat.mul_dvd_mul (show 4 ∣ p-1 by omega) (show 2 ∣ q-1 by omega))
  · exact Or.inr (Nat.mul_dvd_mul (show 4 ∣ p+1 by omega) (show 2 ∣ q+1 by omega))

/-- The totient and divisor sum of a squarefree integer cannot both be four modulo eight. -/
theorem squarefree_signature {n : ℕ} (hn : Squarefree n) :
    ¬ (n.totient % 8 = 4 ∧ sigma 1 n % 8 = 4) := by
  rintro ⟨a,b⟩
  by_cases many : 3 ≤ ((n.primeFactors.erase 2)).card
  · have h := (many_factors hn many).1
    omega
  obtain ⟨e,he,_,hφ,hσ⟩ := split_two hn
  have cases : ((n.primeFactors.erase 2)).card=0 ∨ ((n.primeFactors.erase 2)).card=1 ∨ ((n.primeFactors.erase 2)).card=2 := by omega
  rcases cases with empty|one|two
  · have eq := Finset.card_eq_zero.mp empty
    simp [eq] at hφ
    omega
  · obtain ⟨p,eq⟩ := Finset.card_eq_one.mp one
    simp [eq] at hφ hσ
    rcases he with rfl|rfl <;> norm_num at hσ <;> omega
  · obtain ⟨p,q,ne,eq⟩ := Finset.card_eq_two.mp two
    have op := (odd_prime (n:=n) (p:=p) (by simp [eq])).2
    have oq := (odd_prime (n:=n) (p:=q) (by simp [eq])).2
    simp [eq,ne] at hφ hσ
    rcases two_odd_factors op oq with h|h
    · omega
    · have hz : 8 ∣ sigma 1 n := hσ ▸ dvd_mul_of_dvd_right h _
      omega

/-- A positive shift congruent to four modulo eight forces both squarefree
endpoints to have at most two odd prime divisors. -/
theorem both_small {n d : ℕ} (hn : Squarefree n) (hm : Squarefree (n+d)) (hd : d % 8 = 4)
    (φjump : (n+d).totient = n.totient+d) (σjump : sigma 1 (n+d) = sigma 1 n+d) :
    ((n.primeFactors.erase 2)).card ≤ 2 ∧ (((n+d).primeFactors.erase 2)).card ≤ 2 := by
  constructor
  · by_contra! many
    obtain ⟨a,b⟩ := many_factors hn many
    exact squarefree_signature hm ⟨by omega,by omega⟩
  · by_contra! many
    obtain ⟨a,b⟩ := many_factors hm many
    exact squarefree_signature hn ⟨by omega,by omega⟩

lemma odd_support_product (n : ℕ) : Odd (∏ p ∈ (n.primeFactors.erase 2), p) :=
  ((n.primeFactors.erase 2)).prod_induction id Odd (fun _ _ a b => a.mul b) odd_one
    (fun _ h => Nat.odd_iff.mpr (odd_prime h).2)

lemma even_pair_total (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    3 * ((p-1)*(q-1)) + 3 * ((p+1)*(q+1)) = 3 * (2 * (p*q)) + 6 := by
  obtain ⟨u,rfl⟩ : ∃ u, p=u+1 := ⟨p-1,by omega⟩
  obtain ⟨v,rfl⟩ : ∃ v, q=v+1 := ⟨q-1,by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

lemma even_excess {n : ℕ} (hs : Squarefree n) (even : n % 2 = 0)
    (small : ((n.primeFactors.erase 2)).card ≤ 2) :
    3 * n.totient + sigma 1 n = 3*n ∨ 3 * n.totient + sigma 1 n = 3*n+6 := by
  obtain ⟨e, ee, size, hφ, hσ⟩ := split_two hs
  have eqe : e=2 := by
    rcases ee with rfl|rfl
    · have ho := Nat.odd_iff.mp (odd_support_product n)
      simp only [one_mul] at size
      omega
    · rfl
  subst e
  have cases : ((n.primeFactors.erase 2)).card=0 ∨ ((n.primeFactors.erase 2)).card=1 ∨ ((n.primeFactors.erase 2)).card=2 := by omega
  rcases cases with emp|one|two
  · have eq := Finset.card_eq_zero.mp emp
    simp [eq] at size hφ hσ
    left
    omega
  · obtain ⟨p,eq⟩ := Finset.card_eq_one.mp one
    have hp := (odd_prime (n:=n) (p:=p) (by simp [eq])).1.pos
    simp [eq] at size hφ hσ
    left
    omega
  · obtain ⟨p,q,ne,eq⟩ := Finset.card_eq_two.mp two
    have hp := (odd_prime (n:=n) (p:=p) (by simp [eq])).1.pos
    have hq := (odd_prime (n:=n) (p:=q) (by simp [eq])).1.pos
    simp [eq,ne] at size hφ hσ
    right
    rw [hφ, hσ, size]
    exact even_pair_total p q hp hq

theorem squarefree_pair {n d : ℕ} (hn : Squarefree n) (hm : Squarefree (n+d))
    (hd : d % 8 = 4) (φjump : (n+d).totient = n.totient+d)
    (σjump : sigma 1 (n+d) = sigma 1 n+d) :
    n % 2 = 1 ∧ (n+d) % 2 = 1 ∧
      ((n.primeFactors.erase 2)).card ≤ 2 ∧ (((n+d).primeFactors.erase 2)).card ≤ 2 := by
  obtain ⟨s,t⟩ := both_small hn hm hd φjump σjump
  have odd : n%2=1 := by
    by_contra h
    rcases even_excess hn (by omega) s with h1|h1 <;>
      rcases even_excess hm (by omega) t with h2|h2 <;> omega
  exact ⟨odd,by omega,s,t⟩

lemma semiprime_of_small {n : ℕ} (hs : Squarefree n) (odd : n % 2 = 1)
    (small : ((n.primeFactors.erase 2)).card ≤ 2) (one_lt : 1 < n) (composite : ¬ n.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p*q := by
  obtain ⟨e, ee, size, _, _⟩ := split_two hs
  have eqe : e=1 := by rcases ee with rfl|rfl <;> omega
  subst e
  simp only [one_mul] at size
  have cases : ((n.primeFactors.erase 2)).card=0 ∨ ((n.primeFactors.erase 2)).card=1 ∨ ((n.primeFactors.erase 2)).card=2 := by omega
  rcases cases with emp|one|two
  · have eq := Finset.card_eq_zero.mp emp
    simp [eq] at size
    omega
  · obtain ⟨p,eq⟩ := Finset.card_eq_one.mp one
    have hp := (odd_prime (n:=n) (p:=p) (by simp [eq])).1
    simp [eq] at size
    exact (composite (size ▸ hp)).elim
  · obtain ⟨p,q,ne,eq⟩ := Finset.card_eq_two.mp two
    exact ⟨p,q,(odd_prime (n:=n) (by simp [eq])).1,
      (odd_prime (n:=n) (by simp [eq])).1,ne,by simpa [eq,ne] using size⟩

theorem squarefree_semiprime {n d : ℕ} (hn : Squarefree n) (hm : Squarefree (n+d))
    (hd : d % 8 = 4) (φjump : (n+d).totient = n.totient+d)
    (σjump : sigma 1 (n+d) = sigma 1 n+d) (one_lt : 1<n) (composite : ¬ n.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p*q := by
  obtain ⟨odd,_,small,_⟩ := squarefree_pair hn hm hd φjump σjump
  exact semiprime_of_small hn odd small one_lt composite

lemma repeated_data {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) :
    (p^2*q).totient + (p^2 + p*q) = p^2*q + p ∧
    sigma 1 (p^2*q) = p^2*q + (p^2 + p*q + p + q + 1) := by
  have cop : (p^2).Coprime q := ((Nat.coprime_primes hp hq).2 ne).pow_left 2
  constructor
  · rw [Nat.totient_mul cop, Nat.totient_prime_pow hp (by decide : 0 < 2), Nat.totient_prime hq]
    obtain ⟨a,rfl⟩ : ∃ a, p=a+1 := ⟨p-1,by have := hp.pos; omega⟩
    obtain ⟨b,rfl⟩ : ∃ b, q=b+1 := ⟨q-1,by have := hq.pos; omega⟩
    simp only [Nat.add_sub_cancel, Nat.reduceSub, pow_one]
    ring
  · rw [isMultiplicative_sigma.map_mul_of_coprime cop, sigma_one_apply_prime_pow hp,
      sigma_one_apply, Nat.Prime.sum_divisors hq]
    simp [Finset.sum_range_succ]
    ring

lemma determine_repeated (p q r s : ℤ) (hq : 2 ≤ q) (hs : 2 ≤ s)
    (first : p^2+p*q+r = r^2+r*s+p) (second : 2*p+q=2*r+s) :
    p=r ∧ q=s := by
  have product : (r-p)*(q-1-(r-p))=0 := by linear_combination -first+r*second
  rcases mul_eq_zero.mp product with left|right <;> omega

/-- A positive simultaneous jump cannot connect two products having exactly
two distinct primes, one to exponent two and the other to exponent one. -/
theorem no_two_repeated_triples {p q r s d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (ne : p ≠ q) (nf : r ≠ s) (hd : 0 < d)
    (distance : p^2*q+d = r^2*s)
    (φjump : (r^2*s).totient = (p^2*q).totient+d)
    (σjump : sigma 1 (r^2*s) = sigma 1 (p^2*q)+d) : False := by
  obtain ⟨a,b⟩ := repeated_data hp hq ne
  obtain ⟨c,e⟩ := repeated_data hr hs nf
  have first : p^2+p*q+r = r^2+r*s+p := by omega
  have second : 2*p+q = 2*r+s := by omega
  have two := determine_repeated (p:ℤ) (q:ℤ) (r:ℤ) (s:ℤ)
    (by exact_mod_cast hq.two_le) (by exact_mod_cast hs.two_le)
    (by exact_mod_cast first) (by exact_mod_cast second)
  obtain ⟨pr,qs⟩ : p=r ∧ q=s := by exact_mod_cast two
  subst r
  subst s
  omega

/-
The geometric-sum and square-shape lemmas below are from the project's
proof of OEIS A394399, in proofs/oeis-a394399.lean.
-/
lemma geom_mod_two {p : ℕ} (hp : p % 2 = 1) (e : ℕ) :
    (∑ i ∈ Finset.range (e + 1), p ^ i) % 2 = (e + 1) % 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp, one_pow]
    omega

lemma sq_or_twice_sq_of_sigma_odd :
    ∀ n : ℕ, Odd (ArithmeticFunction.sigma 1 n) → ∃ m : ℕ, n = m ^ 2 ∨ n = 2 * m ^ 2 := by
  intro n
  induction n using Nat.recOnPrimeCoprime with
  | zero => intro _; exact ⟨0, Or.inl (by simp)⟩
  | prime_pow p e hp =>
    intro h
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at h
    rcases hp.eq_two_or_odd with rfl | hpo
    · rcases Nat.even_or_odd' e with ⟨t, rfl | rfl⟩
      · exact ⟨2 ^ t, Or.inl (by ring)⟩
      · exact ⟨2 ^ t, Or.inr (by ring)⟩
    · have := geom_mod_two hpo e
      rw [Nat.odd_iff] at h
      rcases Nat.even_or_odd' e with ⟨t, rfl | rfl⟩
      · exact ⟨p ^ t, Or.inl (by ring)⟩
      · omega
  | coprime a b _ _ hab iha ihb =>
    intro h
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab, Nat.odd_mul] at h
    obtain ⟨x, hx⟩ := iha h.1
    obtain ⟨y, hy⟩ := ihb h.2
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ⟨x * y, Or.inl (by ring)⟩
    · exact ⟨x * y, Or.inr (by ring)⟩
    · exact ⟨x * y, Or.inr (by ring)⟩
    · exact ⟨2 * x * y, Or.inl (by ring)⟩

lemma squares_twelve {x y : ℕ} (eq : x^2+12=y^2) : x=2 := by
  have lt : x < y := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have lb : (x+1)^2 ≤ y^2 := Nat.pow_le_pow_left lt 2
  have hx : x ≤ 5 := by nlinarith
  have x2 : x^2 ≤ 5^2 := Nat.pow_le_pow_left hx 2
  have hy : y ≤ 6 := by
    by_contra! h
    have y2 : 7^2 ≤ y^2 := Nat.pow_le_pow_left h 2
    omega
  interval_cases x <;> interval_cases y <;> norm_num at *

lemma odd_shapes_twelve {n : ℕ} (hn : Odd (sigma 1 n)) (hm : Odd (sigma 1 (n+12))) :
    n=4 := by
  have mixed : ∀ a b : ZMod 9, a^2+12 ≠ 2*b^2 ∧ 2*a^2+12 ≠ b^2 := by decide +kernel
  have twice : ∀ a b : ZMod 8, 2*a^2+12 ≠ 2*b^2 := by decide +kernel
  obtain ⟨x,hx|hx⟩ := sq_or_twice_sq_of_sigma_odd n hn <;>
    obtain ⟨y,hy|hy⟩ := sq_or_twice_sq_of_sigma_odd (n+12) hm
  · rw [hx] at hy
    rw [hx, squares_twelve hy]
    decide
  · rw [hx] at hy
    have hz := congrArg (fun t : ℕ => (t : ZMod 9)) hy
    push_cast at hz
    exact ((mixed x y).1 hz).elim
  · rw [hx] at hy
    have hz := congrArg (fun t : ℕ => (t : ZMod 9)) hy
    push_cast at hz
    exact ((mixed x y).2 hz).elim
  · rw [hx] at hy
    have hz := congrArg (fun t : ℕ => (t : ZMod 8)) hy
    push_cast at hz
    exact (twice x y hz).elim

theorem even_divisor_sums {n : ℕ} (φjump : (n+12).totient = n.totient+12)
    (σjump : sigma 1 (n+12) = sigma 1 n+12) :
    Even (sigma 1 n) ∧ Even (sigma 1 (n+12)) := by
  have ev : Even (sigma 1 n) := by
    by_contra h
    have ho := Nat.not_even_iff_odd.mp h
    have ho' : Odd (sigma 1 (n+12)) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp ho; omega)
    obtain rfl := odd_shapes_twelve ho ho'
    exact (by decide +kernel : ¬ ((4+12 : ℕ).totient = (4:ℕ).totient+12)) φjump
  exact ⟨ev,Nat.even_iff.mpr (by have := Nat.even_iff.mp ev; omega)⟩

/- The following three parity lemmas come from proofs/oeis-a016957.lean in this project. -/
lemma odd_prod_iff {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    Odd (∏ i ∈ s, f i) ↔ ∀ i ∈ s, Odd (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Nat.odd_mul, ih, Finset.forall_mem_insert]

lemma odd_sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    Odd (σ 1 (p ^ e)) ↔ (p ≠ 2 → Even e) := by
  rw [sigma_one_apply_prime_pow hp]
  by_cases h2 : p = 2
  · subst h2
    simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, iff_true]
    rw [Finset.sum_range_succ', Nat.odd_add]
    have : ∑ i ∈ Finset.range e, 2 ^ (i + 1) = 2 * ∑ i ∈ Finset.range e, 2 ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; simp
  · have hpo : Odd p := hp.odd_of_ne_two h2
    simp only [ne_eq, h2, not_false_eq_true, forall_const]
    rw [Nat.odd_iff, Finset.sum_nat_mod,
      Finset.sum_congr rfl (fun i _ => Nat.odd_iff.mp (hpo.pow (n := i))), Nat.even_iff]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    omega

lemma odd_sigma_iff {m : ℕ} (hm : m ≠ 0) :
    Odd (σ 1 m) ↔ ∀ p ∈ m.primeFactors, p ≠ 2 → Even (m.factorization p) := by
  rw [isMultiplicative_sigma.multiplicative_factorization (σ 1) hm, Finsupp.prod,
    Nat.support_factorization, odd_prod_iff]
  exact forall₂_congr fun p hp => odd_sigma_prime_pow (Nat.prime_of_mem_primeFactors hp)

lemma even_sigma_nonempty {n : ℕ} (nz : n ≠ 0) (ev : Even (sigma 1 n)) :
    (((n.primeFactors.erase 2).filter fun p => n.factorization p % 2 = 1)).Nonempty := by
  by_contra! none
  have whole : Odd (sigma 1 n) := (odd_sigma_iff nz).mpr (by
    intro p hp ne
    have miss : p ∉ ((n.primeFactors.erase 2).filter fun p => n.factorization p % 2 = 1) := by rw [none]; simp
    have hs : p ∈ (n.primeFactors.erase 2) := Finset.mem_erase.mpr ⟨ne,hp⟩
    have no : n.factorization p % 2 ≠ 1 := fun h => miss (Finset.mem_filter.mpr ⟨hs,h⟩)
    exact Nat.even_iff.mpr (by omega))
  exact Nat.not_even_iff_odd.mpr whole ev

lemma two_power_totient (n : ℕ) : 2^((n.primeFactors.erase 2)).card ∣ n.totient := by
  rw [Nat.totient_eq_div_primeFactors_mul]
  apply dvd_mul_of_dvd_right _ _
  refine (product_even_power ((n.primeFactors.erase 2)) (fun p => p-1) fun p hp => ?_).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 n.primeFactors))
  have := (odd_prime hp).2
  omega

lemma paired_geometric (p k : ℕ) : p+1 ∣ ∑ i ∈ Finset.range (2*k), p^i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
    obtain ⟨z,hz⟩ := ih
    exact ⟨z+p^(2*k),by rw [hz]; ring⟩

lemma sigma_multiple {p e : ℕ} (hp : p.Prime) (he : Odd e) : p+1 ∣ sigma 1 (p^e) := by
  obtain ⟨k,hk⟩ := he
  rw [sigma_one_apply_prime_pow hp, show e+1=2*(k+1) by omega]
  exact paired_geometric p _

lemma two_odd_exponents {n : ℕ} (nz : n ≠ 0) (many : 2 ≤ (((n.primeFactors.erase 2).filter fun p => n.factorization p % 2 = 1)).card) :
    8 ∣ n.totient ∨ 8 ∣ sigma 1 n := by
  obtain ⟨p,hp,q,hq,ne⟩ := Finset.one_lt_card.mp many
  obtain ⟨hp,ep⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq,eq⟩ := Finset.mem_filter.mp hq
  have cp := odd_prime hp
  have cq := odd_prime hq
  have sub : ({p,q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact (Finset.mem_erase.mp hp).2
    · obtain rfl := Finset.mem_singleton.mp hx
      exact (Finset.mem_erase.mp hq).2
  rcases two_odd_factors cp.2 cq.2 with φcase|σcase
  · left
    rw [Nat.totient_eq_div_primeFactors_mul]
    apply dvd_mul_of_dvd_right _ _
    exact φcase.trans (by simpa [ne] using Finset.prod_dvd_prod_of_subset _ _ (fun p => p-1) sub)
  · right
    rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) nz, Finsupp.prod,
      Nat.support_factorization]
    refine σcase.trans ((Nat.mul_dvd_mul (sigma_multiple cp.1 (Nat.odd_iff.mpr ep))
      (sigma_multiple cq.1 (Nat.odd_iff.mpr eq))).trans ?_)
    simpa [ne] using Finset.prod_dvd_prod_of_subset _ _ (fun p => sigma 1 (p^n.factorization p)) sub

/-- If both functions are four modulo eight, precisely one odd prime has
odd multiplicity and there are at most two distinct odd prime factors. -/
theorem four_signature {n : ℕ} (nz : n ≠ 0) (a : n.totient % 8 = 4) (b : sigma 1 n % 8 = 4) :
    (((n.primeFactors.erase 2).filter fun p => n.factorization p % 2 = 1)).card = 1 ∧ ((n.primeFactors.erase 2)).card ≤ 2 := by
  have po := Finset.card_pos.mpr (even_sigma_nonempty nz (Nat.even_iff.mpr (by omega : sigma 1 n % 2=0)))
  constructor
  · by_contra! h
    rcases two_odd_exponents nz (by omega) with dvd|dvd <;> omega
  · by_contra! many
    have dvd := (show 8 ∣ 2^((n.primeFactors.erase 2)).card from Nat.pow_dvd_pow 2 many).trans (two_power_totient n)
    omega

lemma factor_off_two {n : ℕ} (nz : n ≠ 0) :
    n = 2 ^ n.factorization 2 * ∏ p ∈ (n.primeFactors.erase 2), p ^ n.factorization p := by
  have whole := Nat.prod_primeFactors_pow_factorization nz
  by_cases inS : 2 ∈ n.primeFactors
  · exact whole.trans (Finset.mul_prod_erase _ (fun p : ℕ => p ^ n.factorization p) inS).symm
  · have nd : ¬ 2 ∣ n := fun dvd => inS (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd,nz⟩)
    simpa only [Finset.erase_eq_of_notMem inS, Nat.factorization_eq_zero_of_not_dvd nd,
      pow_zero,one_mul] using whole

lemma extract_one_prime {n : ℕ} (nz : n ≠ 0) (one : (((n.primeFactors.erase 2).filter fun p => n.factorization p % 2 = 1)).card=1) :
    ∃ p t : ℕ, p.Prime ∧ p % 2 = 1 ∧ n = 2 ^ n.factorization 2 * p * t^2 := by
  obtain ⟨p,eq⟩ := Finset.card_eq_one.mp one
  have hmem : p ∈ ((n.primeFactors.erase 2).filter fun p => n.factorization p % 2 = 1) := by rw [eq]; simp
  obtain ⟨hp,ep⟩ := Finset.mem_filter.mp hmem
  let t := ∏ q ∈ (n.primeFactors.erase 2), q ^ (n.factorization q / 2)
  have kernel : (∏ q ∈ (n.primeFactors.erase 2), q^(n.factorization q % 2)) = p := by
    rw [Finset.prod_eq_single_of_mem p hp, ep, pow_one]
    intro q hq ne
    have missing : q ∉ ((n.primeFactors.erase 2).filter fun p => n.factorization p % 2 = 1) := by simp [eq,ne]
    have not_one : n.factorization q % 2 ≠ 1 :=
      fun e => missing (Finset.mem_filter.mpr ⟨hq,e⟩)
    rw [show n.factorization q % 2 = 0 by omega, pow_zero]
  have factors : (∏ q ∈ (n.primeFactors.erase 2), q^n.factorization q) = p*t^2 := by
    rw [← kernel]
    dsimp [t]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q _
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  exact ⟨p,t,(odd_prime hp).1,(odd_prime hp).2,by rw [mul_assoc,← factors]; exact factor_off_two nz⟩

/-- The odd part has just one prime left after all square factors are removed. -/
theorem four_kernel {n : ℕ} (nz : n ≠ 0) (a : n.totient % 8=4) (b : sigma 1 n % 8=4) :
    ((n.primeFactors.erase 2)).card ≤ 2 ∧
      ∃ p t : ℕ, p.Prime ∧ p % 2 = 1 ∧ n = 2 ^ n.factorization 2 * p * t^2 := by
  obtain ⟨one,few⟩ := four_signature nz a b
  exact ⟨few,extract_one_prime nz one⟩

theorem one_sparse_support {n d : ℕ} (hd : d % 8 = 4)
    (φjump : (n+d).totient = n.totient + d) :
    ((n.primeFactors.erase 2)).card ≤ 2 ∨ (((n+d).primeFactors.erase 2)).card ≤ 2 := by
  by_contra! both
  obtain ⟨hn,hm⟩ := both
  have a := (show 8 ∣ 2^((n.primeFactors.erase 2)).card from Nat.pow_dvd_pow 2 hn).trans (two_power_totient n)
  have b := (show 8 ∣ 2^(((n+d).primeFactors.erase 2)).card from Nat.pow_dvd_pow 2 hm).trans (two_power_totient (n+d))
  omega

lemma eight_totient_of_even_sigma {x : ℕ} (pos : 0<x) (eight : 8 ∣ x) (ev : Even (sigma 1 x)) :
    8 ∣ x.totient := by
  obtain ⟨p,hp⟩ := even_sigma_nonempty pos.ne' ev
  obtain ⟨hp,_⟩ := Finset.mem_filter.mp hp
  obtain ⟨prime,op⟩ := odd_prime hp
  have cp : (8:ℕ).Coprime p := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr op)).pow_left 3
  have div := cp.mul_dvd_of_dvd_of_dvd eight (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hp).2)
  have ht := Nat.totient_dvd_of_dvd div
  rw [Nat.totient_mul cp, Nat.totient_prime prime, show (8:ℕ).totient=4 by decide] at ht
  exact (show 8 ∣ 4*(p-1) from Nat.mul_dvd_mul_left 4 (by omega : 2 ∣ p-1)).trans ht

lemma low_four_shape {x : ℕ} (four : x%8=4) (low : x.totient%8=4) (ev : Even (sigma 1 x)) :
    ∃ p a : ℕ, p.Prime ∧ p % 4 = 3 ∧ Odd a ∧ x = 4*p^a := by
  let u := x/4
  have size : x=4*u := by dsimp [u]; omega
  have odd : u%2=1 := by dsimp [u]; omega
  have hp : 0<u := by omega
  have cp : (4:ℕ).Coprime u := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr odd)).pow_left 2
  have tot : x.totient=2*u.totient := by
    conv_lhs => rw [size, Nat.totient_mul cp, show (4:ℕ).totient=2 by decide]
  have sig : sigma 1 x=7*sigma 1 u := by
    conv_lhs => rw [size, isMultiplicative_sigma.map_mul_of_coprime cp,
      show sigma 1 4=7 by decide +kernel]
  have one : ((u.primeFactors.erase 2)).card ≤ 1 := by
    by_contra! h
    have dvd := (show 4∣2^((u.primeFactors.erase 2)).card from Nat.pow_dvd_pow 2 h).trans (two_power_totient u)
    omega
  have sev : Even (sigma 1 u) := Nat.even_iff.mpr (by have := Nat.even_iff.mp ev; omega)
  obtain ⟨p,mem⟩ := even_sigma_nonempty hp.ne' sev
  obtain ⟨mem,ep⟩ := Finset.mem_filter.mp mem
  obtain ⟨prime,op⟩ := odd_prime mem
  have ss : u.primeFactors={p} := by
    ext q
    rw [Finset.mem_singleton]
    constructor
    · intro hq
      have ne : q≠2 := by rintro rfl; have := Nat.dvd_of_mem_primeFactors hq; omega
      exact Finset.card_le_one_iff.mp one (Finset.mem_erase.mpr ⟨ne,hq⟩) mem
    · rintro rfl
      exact (Finset.mem_erase.mp mem).2
  let a := u.factorization p
  have pow : u=p^a := by simpa [ss,a] using Nat.prod_primeFactors_pow_factorization hp.ne'
  have oa : Odd a := Nat.odd_iff.mpr ep
  have ap : 0<a := by have := Nat.odd_iff.mp oa; omega
  have shape : u.totient=p^(a-1)*(p-1) := by
    conv_lhs => rw [pow, Nat.totient_prime_pow prime ap]
  have modp : p%4=3 := by
    by_contra h
    have div : 4∣p-1 := by omega
    have mult : 4∣u.totient := shape ▸ dvd_mul_of_dvd_right div _
    omega
  exact ⟨p,a,prime,modp,oa,by rw [size,pow]⟩

theorem multiple_of_four {n : ℕ} (positive : 0<n) (four : 4∣n)
    (φjump : (n+12).totient=n.totient+12)
    (σjump : sigma 1 (n+12)=sigma 1 n+12) :
    ∃ p a : ℕ, p.Prime ∧ p%4=3 ∧ Odd a ∧ (n=4*p^a ∨ n+12=4*p^a) := by
  obtain ⟨ev,ev'⟩ := even_divisor_sums φjump σjump
  by_cases high : 8∣n
  · have h := eight_totient_of_even_sigma positive high ev
    obtain ⟨p,a,hp,md,oe,sz⟩ := low_four_shape (x:=n+12) (by omega) (by omega) ev'
    exact ⟨p,a,hp,md,oe,Or.inr sz⟩
  · have h := eight_totient_of_even_sigma (show 0<n+12 by omega) (by omega) ev'
    obtain ⟨p,a,hp,md,oe,sz⟩ := low_four_shape (x:=n) (by omega) (by omega) ev
    exact ⟨p,a,hp,md,oe,Or.inl sz⟩

/- The proper-divisor identity is from the project's A056777 semiprime proof. -/
theorem sigma_add_totient (n : ℕ) (hn : n ≠ 0) :
    sigma 1 n + n.totient = 2 * n + ∑ d ∈ n.properDivisors, (d - d.totient) := by
  have h1 : sigma 1 n = ∑ d ∈ n.divisors, d := sigma_one_apply n
  have h2 : ∑ d ∈ n.divisors, d =
      ∑ d ∈ n.divisors, d.totient + ∑ d ∈ n.divisors, (d - d.totient) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    have := Nat.totient_le d
    omega
  have h3 : ∑ d ∈ n.divisors, (d - d.totient) =
      ∑ d ∈ n.properDivisors, (d - d.totient) + (n - n.totient) := by
    rw [← Nat.cons_self_properDivisors hn, Finset.sum_cons]
    omega
  have h4 : ∑ d ∈ n.divisors, d.totient = n := Nat.sum_totient n
  have h5 := Nat.totient_le n
  omega

lemma sum_lower {v : ℕ} (hv : v ≠ 0) : 2*v ≤ v.totient+sigma 1 v := by
  have := sigma_add_totient v hv
  omega

lemma geometric_product {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigma 1 (p^a)*(p-1)+1=p^(a+1) := by
  rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp.one_le]
  have := pow_pos hp.pos (a+1)
  omega

lemma high_products (k v : ℕ) (hv : Odd v) :
    (4*2^k*v).totient=2*2^k*v.totient ∧
    sigma 1 (4*2^k*v) + sigma 1 v = 8 * 2^k * sigma 1 v := by
  have shape : 4*2^k=2^(k+2) := by rw [pow_add]; ring
  have cp := (Nat.coprime_two_left.mpr hv).pow_left (k+2)
  constructor
  · rw [shape,Nat.totient_mul cp,Nat.totient_prime_pow_succ Nat.prime_two]
    simp only [Nat.reduceSub, mul_one, pow_succ]
    ring
  · rw [shape, isMultiplicative_sigma.map_mul_of_coprime cp]
    have s := geometric_product Nat.prime_two (k+2)
    simp only [Nat.reduceSub, mul_one] at s
    have power : (2:ℕ)^(k+2+1)=8*2^k := by
      rw [show k+2+1=k+3 by omega, pow_add]; ring
    rw [power] at s
    calc
      _ = (sigma 1 (2^(k+2))+1) * sigma 1 v := by ring
      _ = _ := by rw [s]

lemma low_products {p : ℕ} (hp : p.Prime) (op : Odd p) (e : ℕ) :
    (4*p^(e+1)).totient + 2*p^e = 2*(p*p^e) ∧
    sigma 1 (4*p^(e+1)) = 7*sigma 1 (p^(e+1)) := by
  have cp : (4:ℕ).Coprime (p^(e+1)) := ((Nat.coprime_two_left.mpr op).pow_left 2).pow_right _
  constructor
  · rw [Nat.totient_mul cp, show (4:ℕ).totient=2 by decide, Nat.totient_prime_pow_succ hp]
    have pred : p-1+1=p := by have := hp.pos; omega
    nlinarith [congrArg (fun x : ℕ => 2*p^e*x) pred]
  · rw [isMultiplicative_sigma.map_mul_of_coprime cp, show sigma 1 4=7 by decide +kernel]

lemma odd_power_mod_eight {p a : ℕ} (hp : p%2=1) (ha : Odd a) : p^a % 8 = p%8 := by
  obtain ⟨k,eq⟩ := ha
  have sq : Nat.ModEq 8 (p^2) 1 := by
    change p^2%8 = 1
    rw [Nat.pow_mod]
    have cases : p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 := by omega
    rcases cases with h|h|h|h <;> rw [h]
  have pow := (sq.pow k).mul_right p
  rw [eq,pow_succ,pow_mul]
  simpa [Nat.ModEq] using pow

/-- Both directions of a simultaneous jump preserve the same linear relation
between the odd part of the high multiple and the power on the low side. -/
lemma high_sigma_bound (b v p u : ℕ)
    (positive : v ≠ 0)
    (relation : b*(2*v) = b*v.totient + (p+1)*u) :
    (p+1)*u ≤ b*sigma 1 v := by
  have h := Nat.mul_le_mul_left b (sum_lower positive)
  nlinarith

lemma low_left_cap (p u S : ℕ) (hp : 1 ≤ p)
    (geom : S*(p-1)+1=p^2*u) (lim : 15*((p+1)*u) ≤ 2*(7*S+12)) :
    p^2*u+38 ≤ 15*u+24*p := by
  obtain ⟨k,rfl⟩ : ∃ k, p=k+1 := ⟨p-1,by omega⟩
  simp only [Nat.add_sub_cancel] at geom
  nlinarith [Nat.mul_le_mul_left k lim]

lemma no_low_left {p e : ℕ} (hp : p.Prime) (modp : p%4=3) (oa : Odd (e+1))
    (φjump : (4*p^(e+1)+12).totient = (4*p^(e+1)).totient+12)
    (σjump : sigma 1 (4*p^(e+1)+12) = sigma 1 (4*p^(e+1))+12) : False := by
  have op : p%2=1 := by omega
  have pm := odd_power_mod_eight op oa
  let v := (p^(e+1)+3)/2
  have dist : 2*v = p^(e+1)+3 := by dsimp [v]; omega
  have vo : v%2=1 := by dsimp [v]; omega
  have vp : 0<v := by omega
  have eq : 4*p^(e+1)+12=4*2^1*v := by omega
  rw [eq] at φjump σjump
  obtain ⟨fL,sL⟩ := low_products hp (Nat.odd_iff.mpr op) e
  obtain ⟨fH,sH⟩ := high_products 1 v (Nat.odd_iff.mpr vo)
  norm_num only [pow_one, Nat.reduceMul] at fH sH φjump σjump
  have dp : 2*v=p*p^e+3 := by rwa [pow_succ'] at dist
  have rel : 2*(2*v)=2*v.totient+(p+1)*p^e := by nlinarith only [dp,fL,fH,φjump]
  have bound := high_sigma_bound 2 v p (p^e) vp.ne' rel
  let S := sigma 1 (p^(e+1))
  have value : 15*sigma 1 v=7*S+12 := by dsimp [S]; omega
  have g : S*(p-1)+1=p^2*p^e := by
    dsimp [S]
    rw [geometric_product hp]
    ring
  have lim : 15*((p+1)*p^e) ≤ 2*(7*S+12) := by omega
  have cap := low_left_cap p (p^e) S hp.one_le g lim
  by_cases three : p=3
  · subst p
    norm_num only [Nat.reducePow, Nat.reduceSub] at g
    omega
  · have seven : 7 ≤ p := by have := hp.two_le; omega
    have ep : 0<e := by
      by_contra! h
      have he : e=0 := by omega
      rw [he,pow_zero] at dp rel
      have := Nat.totient_le v
      omega
    have pow : p≤p^e := by
      calc p=p^1 := by simp
           _ ≤ _ := Nat.pow_le_pow_right hp.pos ep
    have psq : 49 ≤ p^2 := by exact Nat.pow_le_pow_left seven 2
    nlinarith only [Nat.mul_le_mul_right (p^e) psq,cap,pow,seven]

lemma high_left_cap (b p u S T : ℤ) (bp : 1≤b) (pp : 3≤p) (up : 0<u)
    (geom : S*(p-1)+1=p^2*u) (lim : (p+1)*u ≤ b*T)
    (value : 8*b*T+12=7*S+T) : (b-1)*(p^2-8)<7 := by
  have fac : 0 ≤ 8*b-1 := by omega
  have pos : 0 ≤ p-1 := by omega
  have raw : (8*b-1)*((p+1)*u)*(p-1) ≤ b*((8*b-1)*T)*(p-1) := by
    calc
      _ ≤ (8*b-1)*(b*T)*(p-1) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lim fac) pos
      _ = _ := by ring
  have v : (8*b-1)*T=7*S-12 := by nlinarith only [value]
  have rewrite : b*((8*b-1)*T)*(p-1)=7*b*(p^2*u-1)-12*b*(p-1) := by
    rw [v]
    linear_combination 7*b*geom
  rw [rewrite] at raw
  have deficit : ((b-1)*(p^2-8)-7)*u ≤ -7*b-12*b*(p-1) := by nlinarith only [raw]
  by_contra! h
  have low := mul_nonneg (sub_nonneg.mpr h) up.le
  have positive := mul_nonneg (show 0≤b by omega) pos
  nlinarith only [low,deficit,positive,bp]

lemma no_low_right {n p e : ℕ} (hn : 0<n) (hp : p.Prime) (modp : p%4=3) (oa : Odd (e+1))
    (distance : n+12=4*p^(e+1))
    (φjump : (n+12).totient=n.totient+12)
    (σjump : sigma 1 (n+12)=sigma 1 n+12) : False := by
  let t := n/4
  have ht : 0<t := by dsimp [t]; omega
  obtain ⟨k,v,vo,vs⟩ := Nat.exists_eq_two_pow_mul_odd ht.ne'
  let b := 2^k
  have bp : 0<b := pow_pos (by decide) _
  have vp : 0<v := by have := Nat.odd_iff.mp vo; omega
  have N : n=4*2^k*v := by
    calc
      n = 4*t := by dsimp [t]; omega
      _ = 4*(2^k*v) := by rw [vs]
      _ = _ := by ring
  have d : b*v+3=p^(e+1) := by
    have shape : n=4*(b*v) := by simpa only [b,mul_assoc] using N
    omega
  have dp : b*v+3=p*p^e := by rwa [pow_succ'] at d
  rw [distance,N] at φjump σjump
  have op : p%2=1 := by omega
  have pm := odd_power_mod_eight op oa
  obtain ⟨fL,sL⟩ := low_products hp (Nat.odd_iff.mpr op) e
  obtain ⟨fH,sH⟩ := high_products k v vo
  change (4*2^k*v).totient=2*b*v.totient at fH
  change sigma 1 (4*2^k*v)+sigma 1 v=8*b*sigma 1 v at sH
  let S := sigma 1 (p^(e+1))
  have rel : b*(2*v)=b*v.totient+(p+1)*p^e := by nlinarith only [dp,fL,fH,φjump]
  have bound := high_sigma_bound b v p (p^e) vp.ne' rel
  have value : 8*b*sigma 1 v+12=7*S+sigma 1 v := by dsimp [S]; omega
  have g : S*(p-1)+1=p^2*p^e := by dsimp [S]; rw [geometric_product hp]; ring
  have cap := high_left_cap (b:ℤ) (p:ℤ) ((p^e:ℕ):ℤ) (S:ℤ) ((sigma 1 v:ℕ):ℤ)
    (by exact_mod_cast bp) (by exact_mod_cast (show 3≤p by omega))
    (by exact_mod_cast pow_pos hp.pos e)
    (by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp.one_le,
      Nat.cast_one, Nat.cast_pow] using congrArg (fun x : ℕ => (x:ℤ)) g)
    (by exact_mod_cast bound) (by exact_mod_cast value)
  by_cases three : p=3
  · subst p
    have cv : (8:ℕ).Coprime v := (Nat.coprime_two_left.mpr vo).pow_left 3
    have dv : 8∣b := cv.dvd_of_dvd_mul_right (by omega : 8∣b*v)
    have big : 8≤b := Nat.le_of_dvd bp dv
    norm_num at cap
    omega
  · have cv : (4:ℕ).Coprime v := (Nat.coprime_two_left.mpr vo).pow_left 2
    have dv : 4∣b := cv.dvd_of_dvd_mul_right (by omega : 4∣b*v)
    have big : (4:ℤ) ≤ b := by exact_mod_cast Nat.le_of_dvd bp dv
    have psq : (25:ℤ)≤(p:ℤ)^2 := by exact_mod_cast (show 5^2≤p^2 from Nat.pow_le_pow_left (by omega) 2)
    have imposs : (3:ℤ)*17 ≤ ((b:ℤ)-1)*((p:ℤ)^2-8) :=
      mul_le_mul (by omega) (by omega) (by norm_num) (by omega)
    omega

/-- A multiple of four cannot satisfy both jumps in OEIS A056777. -/
theorem not_four_dvd {n : ℕ} (positive : 0<n)
    (φjump : (n+12).totient=n.totient+12)
    (σjump : sigma 1 (n+12)=sigma 1 n+12) : ¬ 4∣n := by
  intro four
  obtain ⟨p,a,hp,md,odd,whereAt⟩ := multiple_of_four positive four φjump σjump
  cases a with
  | zero => exact (by decide : ¬ Odd (0:ℕ)) odd
  | succ e =>
    rcases whereAt with left|right
    · subst n
      exact no_low_left hp md odd φjump σjump
    · exact no_low_right positive hp md odd right φjump σjump

lemma power_product {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p^(e+1)).totient * sigma 1 (p^(e+1)) + p^e = (p^(e+1))^2 := by
  rw [Nat.totient_prime_pow_succ hp]
  have geo := geometric_product hp (e+1)
  have mul := congrArg (fun a : ℕ => p^e*a) geo
  change p^e*(sigma 1 (p^(e+1))*(p-1)+1)=p^e*p^(e+1+1) at mul
  conv at mul => rhs; rw [pow_succ',pow_succ']
  have sq_pow : (p^(e+1))^2=(p*p^e)^2 := by rw [← pow_succ' p e]
  rw [sq_pow]
  nlinarith only [mul]

lemma product_upper (n : ℕ) : n.totient * sigma 1 n ≤ n^2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p e hp =>
    cases e with
    | zero => simp
    | succ j => have h := power_product hp j; omega
  | coprime a b _ _ cop ia ib =>
    rw [Nat.totient_mul cop, isMultiplicative_sigma.map_mul_of_coprime cop, mul_pow]
    nlinarith only [Nat.mul_le_mul ia ib]

theorem two_transfer {v : ℕ} (odd : Odd v)
    (φjump : (2*v+12).totient=(2*v).totient+12)
    (σjump : sigma 1 (2*v+12)=sigma 1 (2*v)+12) :
    (v+6).totient=v.totient+12 ∧ sigma 1 (v+6)=sigma 1 v+4 := by
  have ov : Odd (v+6) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp odd; omega)
  have right : 2*v+12=2*(v+6) := by omega
  rw [right, Nat.totient_mul (Nat.coprime_two_left.mpr ov),
    Nat.totient_mul (Nat.coprime_two_left.mpr odd),
    show (2:ℕ).totient=1 by decide] at φjump
  rw [right, isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_two_left.mpr ov),
    isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_two_left.mpr odd),
    show sigma 1 2=3 by decide +kernel] at σjump
  omega

/-- The odd part at the lower end has product defect at least four times its size. -/
theorem large_odd_part_defect {v : ℕ} (pos : 0<v)
    (φjump : (v+6).totient=v.totient+12)
    (σjump : sigma 1 (v+6)=sigma 1 v+4) :
    v.totient*sigma 1 v + 4*v + 12 ≤ v^2 := by
  have bound := product_upper (v+6)
  rw [φjump,σjump] at bound
  have lower := sum_lower pos.ne'
  have dom : v ≤ sigma 1 v := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self v pos.ne')
  nlinarith only [bound,lower,dom]

theorem not_twice_power {p e : ℕ} (hp : p.Prime) (op : Odd p)
    (φjump : (2*p^(e+1)+12).totient=(2*p^(e+1)).totient+12)
    (σjump : sigma 1 (2*p^(e+1)+12)=sigma 1 (2*p^(e+1))+12) : False := by
  obtain ⟨f,s⟩ := two_transfer (op.pow (n:=e+1)) φjump σjump
  have deficit := large_odd_part_defect (pow_pos hp.pos (e+1)) f s
  have exact := power_product hp e
  have le : p^e ≤ p^(e+1) := Nat.pow_le_pow_right hp.pos (by omega)
  omega

lemma non_power_defect {m : ℕ} (hm : 1 < m) (notpow : ¬ IsPrimePow m) :
    m.totient * sigma 1 m + m ≤ m^2 := by
  let p := m.minFac
  let v := ordCompl[p] m
  have prime : p.Prime := Nat.minFac_prime (by omega)
  have nz : m ≠ 0 := by omega
  have exp_pos := prime.factorization_pos_of_dvd nz (Nat.minFac_dvd m)
  obtain ⟨e,he⟩ : ∃ e, m.factorization p=e+1 := ⟨m.factorization p-1,by omega⟩
  have size : p^(e+1)*v=m := by
    have h := Nat.ordProj_mul_ordCompl_eq_self m p
    simpa only [v,he] using h
  have vp := Nat.ordCompl_pos p nz
  have two : 2≤v := by
    by_contra! h
    have ev : v=1 := by change 0<v at vp; omega
    exact notpow ⟨p,e+1,prime.prime,by omega,by simpa [ev] using size⟩
  have le : p≤v := Nat.minFac_le_of_dvd two (Nat.ordCompl_dvd m p)
  have cp : (p^(e+1)).Coprime v := (Nat.coprime_ordCompl prime nz).pow_left _
  have bound := Nat.mul_le_mul_left ((p^(e+1)).totient * sigma 1 (p^(e+1))) (product_upper v)
  have term : p^(e+1)*v ≤ p^e*v^2 := by
    rw [pow_succ]
    nlinarith only [Nat.mul_le_mul_left (p^e*v) le]
  have identity := congrArg (fun z : ℕ => z*v^2) (power_product prime e)
  rw [← size, Nat.totient_mul cp, isMultiplicative_sigma.map_mul_of_coprime cp, mul_pow]
  nlinarith only [bound,term,identity]

lemma cot_power {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p^(e+1)).totient + p^e = p^(e+1) := by
  rw [Nat.totient_prime_pow_succ hp, pow_succ]
  have pred : p-1+1=p := by have := hp.pos; omega
  nlinarith only [congrArg (fun x : ℕ => p^e*x) pred]

/-- A composite prime power is never the smaller member of a positive
simultaneous jump of the same size in the two arithmetic functions. -/
theorem no_lower_power {n d : ℕ} (composite : ¬ n.Prime) (hd : 0<d)
    (φjump : (n+d).totient=n.totient+d) (σjump : sigma 1 (n+d)=sigma 1 n+d) :
    ¬ IsPrimePow n := by
  intro power
  obtain ⟨p,k,prime,hk,eq⟩ := (isPrimePow_nat_iff n).mp power
  obtain ⟨e,rfl⟩ : ∃ e, k=e+1 := ⟨k-1,by omega⟩
  subst n
  have ep : e ≠ 0 := by rintro rfl; exact composite (by simpa using prime)
  have full : 0<p^(e+1) := pow_pos prime.pos _
  have le : p^e ≤ p^(e+1) := Nat.pow_le_pow_right prime.pos (by omega)
  have partner : IsPrimePow (p^(e+1)+d) := by
    by_contra miss
    have hi := non_power_defect (show 1<p^(e+1)+d by omega) miss
    rw [φjump, σjump] at hi
    have ld := Nat.mul_le_mul_left d (sum_lower full.ne')
    nlinarith only [hi,ld,power_product prime e,le,hd]
  obtain ⟨q,b,hq,bp,size⟩ := (isPrimePow_nat_iff _).mp partner
  obtain ⟨j,rfl⟩ : ∃ j, b=j+1 := ⟨b-1,by omega⟩
  have hφ := cot_power hq j
  rw [size] at hφ
  have hψ := cot_power prime e
  have powers : p^e=q^j := by omega
  have dvd : p∣q^j := powers ▸ dvd_pow_self _ ep
  have same := (Nat.prime_dvd_prime_iff_eq prime hq).mp (prime.dvd_of_dvd_pow dvd)
  subst q
  have eqa := Nat.pow_right_injective prime.two_le powers
  subst j
  omega

lemma upper_power_cap (p u S : ℕ) (hp : 1≤p) (geom : S*(p-1)+1=p^2*u)
    (lim : (13*p+11)*u ≤ 12*S+12) : p^2*u+24 ≤ (2*p+11)*u+12*p := by
  obtain ⟨k,rfl⟩ : ∃ k, p=k+1 := ⟨p-1,by omega⟩
  simp only [Nat.add_sub_cancel] at geom
  nlinarith only [geom, Nat.mul_le_mul_left k lim]

lemma no_upper_three {n e : ℕ} (high : n+12=3^(e+1)) (e2 : 2≤e)
    (φjump : (n+12).totient=n.totient+12) : False := by
  let u := 3^e
  let v := u-4
  have u9 : 9≤u := Nat.pow_le_pow_right (by decide : 0<3) e2
  have three : 3∣u := dvd_pow_self _ (by omega)
  have odd : Odd u := (by decide : Odd (3:ℕ)).pow
  have v3 : 2<v := by dsimp [v]; omega
  have cp : (3:ℕ).Coprime v := Nat.prime_three.coprime_iff_not_dvd.mpr (by dsimp [v]; omega)
  have size : n=3*v := by dsimp [v]; rw [pow_succ'] at high; change n+12=3*u at high; omega
  rw [high,size,Nat.totient_mul cp,Nat.totient_prime_pow_succ Nat.prime_three,
    show (3:ℕ).totient=2 by decide] at φjump
  change u*(3-1)=2*v.totient+12 at φjump
  have := Nat.even_iff.mp (Nat.totient_even v3)
  have := Nat.odd_iff.mp odd
  omega

/-- The upper endpoint of a composite solution at distance twelve cannot be a prime power. -/
theorem no_upper_power {n : ℕ} (one_lt : 1<n) (composite : ¬ n.Prime)
    (φjump : (n+12).totient=n.totient+12) (σjump : sigma 1 (n+12)=sigma 1 n+12) :
    ¬ IsPrimePow (n+12) := by
  intro high
  obtain ⟨p,a,prime,ap,sz⟩ := (isPrimePow_nat_iff _).mp high
  obtain ⟨e,rfl⟩ : ∃ e, a=e+1 := ⟨a-1,by omega⟩
  have even := (even_divisor_sums φjump σjump).2
  have notOdd : ¬ Odd (sigma 1 (p^(e+1))) := by rw [sz]; exact Nat.not_odd_iff_even.mpr even
  have ne2 : p ≠ 2 := by rintro rfl; exact notOdd ((odd_sigma_prime_pow Nat.prime_two).mpr (by simp))
  have oddexp : Odd (e+1) := Nat.not_even_iff_odd.mp (fun ev => notOdd ((odd_sigma_prime_pow prime).mpr (fun _ => ev)))
  have nonzero : e≠0 := by
    rintro rfl
    have mprime : (n+12).Prime := by simpa only [pow_one,sz] using (show (p^(0+1)).Prime by simpa using prime)
    have t := Nat.totient_prime mprime
    exact composite ((Nat.totient_eq_iff_prime (by omega)).mp (by omega))
  have e2 : 2≤e := by have := Nat.odd_iff.mp oddexp; omega
  by_cases three : p=3
  · subst p
    exact no_upper_three sz.symm e2 φjump
  · have five : 5≤p := by have := prime.two_le; have := prime.odd_of_ne_two ne2; obtain ⟨j,hj⟩ := this; omega
    let u := p^e
    let S := sigma 1 (p^(e+1))
    have sv : S=sigma 1 n+12 := by dsimp [S]; rw [sz,σjump]
    have nv : n+12=p*u := by simpa only [u,pow_succ'] using sz.symm
    have geo : S*(p-1)+1=p^2*u := by dsimp [S,u]; rw [geometric_product prime]; ring
    have exactp := power_product prime e
    rw [sz,φjump,σjump] at exactp
    change (n.totient+12)*(sigma 1 n+12)+u=(n+12)^2 at exactp
    have cot := cot_power prime e
    rw [sz,φjump] at cot
    change n.totient+12+u=n+12 at cot
    have lower := non_power_defect one_lt (no_lower_power composite (by decide : 0<12) φjump σjump)
    have limit : (13*p+11)*u ≤12*S+12 := by nlinarith only [exactp,cot,lower,nv,sv]
    have cap := upper_power_cap p u S prime.one_le geo limit
    have sq : 5*p≤p^2 := by nlinarith only [Nat.mul_le_mul_right p five]
    have lhs := Nat.mul_le_mul_right u (show 2*p+15≤p^2 by omega)
    have ue : p^2≤u := Nat.pow_le_pow_right prime.pos e2
    nlinarith only [sq,lhs,ue,cap]

/- The divisor-sum formulas and excess lower bound below are from the merged
semiprime step in proofs/oeis-a056777.R1.H1.lean. -/
theorem sig_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, Nat.Prime.sum_divisors hp]

theorem tot_prime {p : ℕ} (hp : p.Prime) : p.totient + 1 = p := by
  rw [Nat.totient_prime hp]
  have := hp.two_le
  omega

theorem sig_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    sigma 1 (p * q) = p * q + p + q + 1 := by
  rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_primes hp hq).2 hne),
    sig_prime hp, sig_prime hq]
  ring

theorem tot_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (p * q).totient + p + q = p * q + 1 := by
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).2 hne), Nat.totient_prime hp,
    Nat.totient_prime hq]
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 1 := ⟨q - 1, by have := hq.two_le; omega⟩
  simp
  ring

/-- Outside primes, prime squares and products of two distinct primes the excess is `≥ 3`. -/
theorem excess_ge_three (m : ℕ) (hm : 2 ≤ m) (hnp : ¬ m.Prime)
    (hsq : ¬ ∃ r, r.Prime ∧ m = r * r)
    (hrt : ¬ ∃ r t, r.Prime ∧ t.Prime ∧ r ≠ t ∧ m = r * t) :
    2 * m + 3 ≤ sigma 1 m + m.totient := by
  have hr : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hlt : m.minFac < m := (Nat.not_prime_iff_minFac_lt hm).1 hnp
  obtain ⟨t, ht⟩ := Nat.minFac_dvd m
  set r := m.minFac with hrdef
  have hr2 := hr.two_le
  have ht2 : 2 ≤ t := by
    rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with h | h | h
    · subst h; omega
    · subst h; omega
    · exact h
  have htm : t < m := by nlinarith
  have hne : r ≠ t := fun h => hsq ⟨r, hr, by rw [ht, h]⟩
  have htnp : ¬ t.Prime := fun htp => hrt ⟨r, t, hr, htp, hne, ht⟩
  have hft : 2 ≤ t - t.totient := by
    have h1 := Nat.totient_lt t (by omega)
    have h2 : t.totient ≠ t - 1 := fun h => htnp ((Nat.totient_eq_iff_prime (by omega)).1 h)
    omega
  have hfr : r - r.totient = 1 := by
    have := tot_prime hr
    omega
  have hsub : ({r, t} : Finset ℕ) ⊆ m.properDivisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_properDivisors]
    rcases hx with rfl | rfl
    · exact ⟨⟨t, ht⟩, hlt⟩
    · exact ⟨⟨r, by rw [ht, mul_comm]⟩, htm⟩
  have hsum : (r - r.totient) + (t - t.totient) ≤ ∑ d ∈ m.properDivisors, (d - d.totient) := by
    have hp2 : ∑ d ∈ ({r, t} : Finset ℕ), (d - d.totient) = (r - r.totient) + (t - t.totient) :=
      Finset.sum_pair hne
    have h' : ∑ d ∈ ({r, t} : Finset ℕ), (d - d.totient) ≤
        ∑ d ∈ m.properDivisors, (d - d.totient) := Finset.sum_le_sum_of_subset hsub
    omega
  have := sigma_add_totient m (by omega)
  omega


lemma squarefree_many_of_excess {n : ℕ} (h : Squarefree n) (odd : n%2=1)
    (one : 1<n) (excess : 2*n+3 ≤ sigma 1 n+n.totient) : 3≤((n.primeFactors.erase 2)).card := by
  by_contra! few
  by_cases prime : n.Prime
  · have := sig_prime prime
    have := tot_prime prime
    omega
  · obtain ⟨p,q,hp,hq,ne,rfl⟩ := semiprime_of_small h odd (by omega) one prime
    have := sig_mul hp hq ne
    have := tot_mul hp hq ne
    omega

lemma odd_support_eq {n : ℕ} (odd : n%2=1) : (n.primeFactors.erase 2)=n.primeFactors := by
  apply Finset.erase_eq_of_notMem
  intro h
  have := Nat.dvd_of_mem_primeFactors h
  omega

/-- An odd integer which gives the residue four for both functions and is
not a prime power has two prime factors, with exponents of opposite parity. -/
theorem odd_two_powers {n : ℕ} (one : 1<n) (odd : n%2=1) (notpow : ¬ IsPrimePow n)
    (φfour : n.totient%8=4) (σfour : sigma 1 n%8=4) :
    ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ n=p^(2*a+1)*q^(2*b+2) := by
  have nz : n≠0 := by omega
  obtain ⟨oneOdd,few⟩ := four_signature nz φfour σfour
  have whole := odd_support_eq odd
  have nontriv := (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2≤n)).mp notpow
  have two : ((n.primeFactors.erase 2)).card=2 := by
    have lt := Finset.one_lt_card_iff_nontrivial.mpr nontriv
    rw [← whole] at lt
    omega
  obtain ⟨p,single⟩ := Finset.card_eq_one.mp oneOdd
  have mem : p ∈ ((n.primeFactors.erase 2).filter fun p => n.factorization p % 2 = 1) := by rw [single]; simp
  obtain ⟨pin,pa⟩ := Finset.mem_filter.mp mem
  have rest : (((n.primeFactors.erase 2)).erase p).card = 1 := by rw [Finset.card_erase_of_mem pin,two]
  obtain ⟨q,eqrest⟩ := Finset.card_eq_one.mp rest
  have qrest : q∈((n.primeFactors.erase 2)).erase p := by rw [eqrest]; simp
  have ne : p≠q := (Finset.mem_erase.mp qrest).1.symm
  have seteq : (n.primeFactors.erase 2)={p,q} := by rw [← eqrest, Finset.insert_erase pin]
  have qin : q ∈ (n.primeFactors.erase 2) := by simp [seteq]
  have qp := (odd_prime qin).1
  have qeven : n.factorization q % 2 = 0 := by
    by_contra! hv
    have eq : q∈((n.primeFactors.erase 2).filter fun p => n.factorization p % 2 = 1) := Finset.mem_filter.mpr ⟨qin,by omega⟩
    rw [single] at eq
    exact ne (Finset.mem_singleton.mp eq).symm
  have qpos := qp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors (whole ▸ qin))
  obtain ⟨a,ha⟩ : ∃ a, n.factorization p=2*a+1 := ⟨n.factorization p/2,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b, n.factorization q=2*b+2 := ⟨n.factorization q/2-1,by omega⟩
  refine ⟨p,q,a,b,(odd_prime pin).1,qp,ne,?_⟩
  have prod := Nat.prod_primeFactors_pow_factorization nz
  rw [← whole,seteq] at prod
  simpa [ne,ha,hb] using prod

/-- A nonsquarefree integer with at most three prime factors, counted with
multiplicity, is a prime power or has the form p²q for distinct primes. -/
lemma short_repeated {n : ℕ} (nz : n≠0) (repeated : ¬Squarefree n)
    (notpow : ¬IsPrimePow n) (short : n.primeFactorsList.length≤3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ n=p^2*q := by
  have not_power (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : 0<k) (eq : n=p^k) : False :=
    notpow ((isPrimePow_nat_iff n).mpr ⟨p,k,hp,hk,eq.symm⟩)
  have dup : ¬ n.primeFactorsList.Nodup :=
    fun h => repeated ((Nat.squarefree_iff_nodup_primeFactorsList nz).mpr h)
  have prod := Nat.prod_primeFactorsList nz
  have primes : ∀ p ∈ n.primeFactorsList, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactorsList h
  match h : n.primeFactorsList with
  | [] => simp [h] at dup
  | [p] => simp [h] at dup
  | [p,q] =>
    rw [h] at dup prod primes
    by_cases ne : p=q
    · subst q
      exact (not_power p (primes p (by simp)) 2 (by decide) (by simpa [pow_two] using prod.symm)).elim
    · simp [ne] at dup
  | [p,q,r] =>
    rw [h] at dup prod primes
    have hp := primes p (by simp)
    have hq := primes q (by simp)
    have hr := primes r (by simp)
    simp only [List.prod_cons,List.prod_nil,mul_one] at prod
    by_cases eq : p=q
    · subst q
      by_cases same : p=r
      · subst r
        exact (not_power p hp 3 (by decide) (by rw [← prod]; ring)).elim
      · exact ⟨p,r,hp,hr,same,by rw [← prod]; ring⟩
    · by_cases pr : p=r
      · subst r
        exact ⟨p,q,hp,hq,eq,by rw [← prod]; ring⟩
      · by_cases qr : q=r
        · subst r
          exact ⟨q,p,hq,hp,Ne.symm eq,by rw [← prod]; ring⟩
        · simp [eq,pr,qr] at dup
  | _::_::_::_::_ => simp [h] at short; omega

theorem four_multiplicities {n : ℕ} (one : 1<n) (hn : ¬Squarefree n) (hm : ¬Squarefree (n+12))
    (np : ¬IsPrimePow n) (mp : ¬IsPrimePow (n+12))
    (f : (n+12).totient=n.totient+12) (s : sigma 1 (n+12)=sigma 1 n+12) :
    4≤n.primeFactorsList.length ∨ 4≤(n+12).primeFactorsList.length := by
  by_contra! both
  obtain ⟨p,q,hp,hq,ne,size⟩ := short_repeated (by omega) hn np (by omega)
  obtain ⟨r,t,hr,ht,nf,upper⟩ := short_repeated (by omega) hm mp (by omega)
  exact no_two_repeated_triples hp hq hr ht ne nf (by decide : 0<12)
    (by rw [← size,← upper]) (by rwa [← upper,← size]) (by rwa [← upper,← size])

/-- For an even starting value only twice an odd number remains. On its
odd part the argument advances by six and the two function increments differ. -/
def H1 : Prop :=
  ∀ v : ℕ, 1 < v → Odd v → ¬ IsPrimePow v →
    v.totient * sigma 1 v + 4*v + 12 ≤ v^2 →
    (v+6).totient = v.totient+12 → sigma 1 (v+6) = sigma 1 v+4 → False

/-- The squarefree odd endpoint must have at least three distinct prime
divisors. The other endpoint has precisely two primes and the displayed exponents. -/
def H2 : Prop :=
  ∀ x y : ℕ, Odd x → Squarefree x → 3 ≤ x.primeFactors.card →
    (∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ y = p^(2*a+1)*q^(2*b+2)) →
    ((x+12 = y ∧ y.totient = x.totient+12 ∧ sigma 1 y = sigma 1 x+12) ∨
     (y+12 = x ∧ x.totient = y.totient+12 ∧ sigma 1 x = sigma 1 y+12)) → False

/-- For two odd nonsquarefree endpoints neither can be a prime power.
One has exactly two distinct primes, and one has at least four prime factors
counted with multiplicity. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬ Squarefree n → ¬ Squarefree (n+12) →
    ¬ IsPrimePow n → ¬ IsPrimePow (n+12) →
    (n.primeFactors.card = 2 ∨ (n+12).primeFactors.card = 2) →
    (4 ≤ n.primeFactorsList.length ∨ 4 ≤ (n+12).primeFactorsList.length) →
    Even (sigma 1 n) →
    (n+12).totient = n.totient+12 → sigma 1 (n+12) = sigma 1 n+12 → False

lemma even_case (h : H1) {n : ℕ} (one : 2<n) (even : n%2=0)
    (f : (n+12).totient=n.totient+12) (s : sigma 1 (n+12)=sigma 1 n+12) : False := by
  have four := not_four_dvd (by omega : 0<n) f s
  obtain ⟨v,size⟩ : 2∣n := by omega
  have odd : Odd v := Nat.odd_iff.mpr (by omega)
  subst n
  obtain ⟨fv,sv⟩ := two_transfer odd f s
  have deficit := large_odd_part_defect (by omega : 0<v) fv sv
  have notpow : ¬IsPrimePow v := by
    intro hp
    obtain ⟨p,a,prime,apos,eq⟩ := (isPrimePow_nat_iff v).mp hp
    obtain ⟨e,rfl⟩ : ∃ e, a=e+1 := ⟨a-1,by omega⟩
    rw [← eq] at deficit
    have b := power_product prime e
    have le : p^e ≤ p^(e+1) := Nat.pow_le_pow_right prime.pos (by omega)
    omega
  exact h v (by omega) odd notpow deficit fv sv

lemma mixed_case (h : H2) {x y : ℕ} (ox : x%2=1) (oy : y%2=1) (sx : Squarefree x)
    (xone : 1<x) (yone : 1<y) (exc : 2*x+3 ≤ sigma 1 x+x.totient) (np : ¬IsPrimePow y)
    (pair : (x+12=y ∧ y.totient=x.totient+12 ∧ sigma 1 y=sigma 1 x+12) ∨
      (y+12=x ∧ x.totient=y.totient+12 ∧ sigma 1 x=sigma 1 y+12)) : False := by
  have many := squarefree_many_of_excess sx ox xone exc
  obtain ⟨fr,sr⟩ := many_factors sx many
  have residues : y.totient%8=4 ∧ sigma 1 y%8=4 := by
    rcases pair with ⟨_,f,s⟩|⟨_,f,s⟩ <;> constructor <;> omega
  exact h x y (Nat.odd_iff.mpr ox) sx (by rwa [← odd_support_eq ox])
    (odd_two_powers yone oy np residues.1 residues.2) pair

theorem main : H1 → H2 → H3 → OMA.R_oeis_a056777_R1.H2 := by
  intro h1 h2 h3 n one composite nonsemi f s
  have two : 2<n := by
    by_contra! le
    have e : n=2 := by omega
    exact composite (e.symm ▸ Nat.prime_two)
  by_cases even : n%2=0
  · exact even_case h1 two even f s
  have odd : n%2=1 := by omega
  have odd' : (n+12)%2=1 := by omega
  have np := no_lower_power composite (by decide : 0<12) f s
  have mp := no_upper_power one composite f s
  have excess := excess_ge_three n (by omega) composite
    (fun ⟨p,hp,eq⟩ => nonsemi ⟨p,p,hp,hp,eq⟩)
    (fun ⟨p,q,hp,hq,_,eq⟩ => nonsemi ⟨p,q,hp,hq,eq⟩)
  by_cases sn : Squarefree n
  · by_cases sm : Squarefree (n+12)
    · obtain ⟨p,q,hp,hq,_,eq⟩ := squarefree_semiprime sn sm (by decide) f s one composite
      exact nonsemi ⟨p,q,hp,hq,eq⟩
    · exact mixed_case h2 odd odd' sn one (by omega) excess mp (Or.inl ⟨rfl,f,s⟩)
  · by_cases sm : Squarefree (n+12)
    · exact mixed_case h2 odd' odd sm (by omega) one (by omega) np (Or.inr ⟨rfl,f,s⟩)
    · have sparse := one_sparse_support (n:=n) (d:=12) (by decide) f
      rw [odd_support_eq odd,odd_support_eq odd'] at sparse
      have a := Finset.one_lt_card_iff_nontrivial.mpr ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2≤n)).mp np)
      have b := Finset.one_lt_card_iff_nontrivial.mpr ((Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega : 2≤n+12)).mp mp)
      exact h3 n one (Nat.odd_iff.mpr odd) sn sm np mp (by omega)
        (four_multiplicities one sn sm np mp f s) (even_divisor_sums f s).1 f s

end OMA.R_oeis_a056777_R1_H2_R1

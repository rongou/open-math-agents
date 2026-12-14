import OMAReductions.R_oeis_a160595_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A unique largest-prime candidate for an odd squarefree counterexample to Ordowski's conjecture

Remove the largest prime P and write the cofactor as m. An odd quotient
c = 2(n−1)/φ(n) gives c (φ(m)/2) (P−1) = mP−1. Subtracting
m(P−1) leaves d(P−1) = m−1, where d = c (φ(m)/2) − m. An elementary product bound on the primes dividing m
puts d strictly between zero and h = φ(m)/2. Hence d is uniquely
h − (m mod h), and m admits at most one candidate P = 1 + (m−1)/d.
Its quotient (m+d)/h must be odd. The first hypothesis excludes
products with at most four primes and sharpens the bound for multiples
of three. The second tests the unique extension of each remaining cofactor.
-/

namespace OMA.R_oeis_a160595_R1_H2_R1

/-- Lower bounds on the number of distinct primes in a counterexample. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → Squarefree n → ¬ n.Prime →
    ¬ n.totient ∣ n - 1 → n.totient ∣ 2 * (n - 1) →
    5 ≤ n.primeFactors.card ∧ (3 ∣ n → 50 ≤ (n.primeFactors.erase 5).card)

/-- Exclude the unique largest-prime extension for every eligible cofactor. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 < m → Odd m → Squarefree m → 4 ≤ m.primeFactors.card →
    (3 ∣ m → 49 ≤ (m.primeFactors.erase 5).card) →
    let h := m.totient / 2
    let d := h - m % h
    let p := 1 + (m - 1) / d
    d ∣ m - 1 → Odd ((m + d) / h) → (∀ q ∈ m.primeFactors, q < p) → ¬ p.Prime

open Finset

theorem sparse_product (t : ℕ) (S : Finset ℕ) (limits : ∀ q∈S, 3≤q ∧ q≤t+2) :
    2*(∏ q∈S, q) ≤ (t+2)*(∏ q∈S, (q-1)) := by
  induction t generalizing S with
  | zero =>
    have empty : S=∅ := eq_empty_iff_forall_notMem.mpr (fun q hq => by have := limits q hq; omega)
    simp [empty]
  | succ t ih =>
    let k := t+3
    by_cases h : k∈S
    · let A := S.erase k
      have smaller : ∀ q∈A, 3≤q ∧ q≤t+2 := by
        intro q hq
        obtain ⟨ne,mem⟩ := mem_erase.mp hq
        have old := limits q mem
        dsimp [k] at ne
        omega
      have b := ih A smaller
      have inserted : insert k A=S := insert_erase h
      rw [←inserted,prod_insert (notMem_erase k S),prod_insert (notMem_erase k S)]
      have e : k-1=t+2 := rfl
      rw [e]
      change 2*(k*∏ q∈A,q) ≤ k*((t+2)*∏ q∈A,(q-1))
      exact (by simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using Nat.mul_le_mul_left k b)
    · have smaller : ∀ q∈S, 3≤q ∧ q≤t+2 := by
        intro q hq
        have ne : q≠k := fun e => h (e ▸ hq)
        have old := limits q hq
        dsimp [k] at ne
        omega
      exact (ih S smaller).trans (Nat.mul_le_mul_right _ (by omega))

theorem totient_bound (m L : ℕ) (ho : Odd m) (hl : 2≤L)
    (bounds : ∀ q∈m.primeFactors, q≤L) : 2*m ≤ L*m.totient := by
  let A := ∏ q∈m.primeFactors, q
  let B := ∏ q∈m.primeFactors, (q-1)
  have low (q : ℕ) (hq : q∈m.primeFactors) : 3≤q := by
    have two := (Nat.prime_of_mem_primeFactors hq).two_le
    by_contra! small
    have e : q=2 := by omega
    subst q
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hq))
  have ratio := sparse_product (L-2) m.primeFactors (fun q hq => ⟨low q hq,by have := bounds q hq; omega⟩)
  rw [Nat.sub_add_cancel hl] at ratio
  change 2*A≤L*B at ratio
  have cross : m.totient*A=m*B := Nat.totient_mul_prod_primeFactors m
  have pos : 0<B := prod_pos fun q hq => by have := low q hq; omega
  apply Nat.le_of_mul_le_mul_right (c:=B) _ pos
  calc
    2*m*B = m.totient*(2*A) := by nlinarith only [cross]
    _ ≤ m.totient*(L*B) := Nat.mul_le_mul_left _ ratio
    _ = L*m.totient*B := by ring

theorem cofactor_cutoff (m P : ℕ) (hm : 2 < m) (ho : Odd m) (hP : 3≤P)
    (largest : ∀ q∈m.primeFactors, q<P) : m-1 < (P-1)*(m.totient/2) := by
  have t := totient_bound m (P-1) ho (by omega) (fun q h => by have := largest q h; omega)
  obtain ⟨v,hv⟩ := Nat.totient_even hm
  have e : m.totient=2*(m.totient/2) := by omega
  rw [e] at t
  have result : m ≤ (P-1)*(m.totient/2) := by nlinarith only [t]
  omega

theorem identify {m h d : ℕ} (pos : 0 < d) (small : d < h) (dvd : h ∣ m + d) :
    d = h - m % h := by
  have hm : m % h < h := Nat.mod_lt _ (by omega)
  have residual : (m % h + d) % h = 0 := by
    simpa only [Nat.mod_add_mod] using (Nat.mod_eq_zero_of_dvd dvd)
  obtain ⟨k, eq⟩ := Nat.dvd_of_mod_eq_zero residual
  have one : k=1 := by
    by_contra! no
    rcases Nat.eq_zero_or_pos k with zero | kp
    · simp [zero] at eq; omega
    · have too := Nat.mul_le_mul_left h (show 2≤k by omega)
      omega
  rw [one,Nat.mul_one] at eq
  omega

theorem recover {m p c : ℕ} (hm : 2 < m) (hp : p.Prime) (cop : m.Coprime p)
    (eq : 2 * (m * p - 1) = (m * p).totient * c) :
    let h := m.totient / 2
    let d := h * c - m
    0 < d ∧ d * (p - 1) = m - 1 ∧ d ∣ m - 1 ∧ h ∣ m + d ∧ (m + d) / h = c ∧ p = 1 + (m - 1) / d := by
  let h := m.totient / 2
  let d := h * c - m
  change 0 < d ∧ d * (p - 1) = m - 1 ∧ d ∣ m - 1 ∧ h ∣ m + d ∧ (m + d) / h = c ∧ p = 1 + (m - 1) / d
  obtain ⟨a,ha⟩ := Nat.totient_even hm
  have evenφ : m.totient = 2 * h := by dsimp [h]; omega
  have posφ := Nat.totient_pos.mpr (by omega : 0 < m)
  have posh : 0 < h := by omega
  have pp := Nat.sub_add_cancel hp.one_lt.le
  have npos := Nat.mul_pos (by omega : 0 < m) hp.pos
  have nn : m*p-1+1=m*p := by omega
  rw [Nat.totient_mul cop, Nat.totient_prime hp, evenφ] at eq
  have base : h*c*(p-1) = m*(p-1)+(m-1) := by
    have mm : m-1+1=m := by omega
    nlinarith only [eq,nn,congrArg (m*·) pp,mm]
  have mh : m < h*c := by
    by_contra! bad
    have less := Nat.mul_le_mul_right (p-1) bad
    omega
  have dp : 0 < d := by dsimp [d]; omega
  have sum : m+d=h*c := by dsimp [d]; omega
  have de : d*(p-1)=m-1 := by nlinarith only [congrArg (·*(p-1)) sum,base]
  refine ⟨dp, de, ⟨p-1,de.symm⟩, ⟨c,sum⟩, ?_, ?_⟩
  · rw [sum,Nat.mul_div_cancel_left _ posh]
  · rw [←de,Nat.mul_div_cancel_left _ dp]; omega

theorem main : H1 → H2 → OMA.R_oeis_a160595_R1.H2 := by
  intro small exclude n hn odd sq composite notfull divides
  obtain ⟨bound, bound3⟩ := small n hn odd sq composite notfull divides
  obtain ⟨c,eq⟩ := divides
  have oc : Odd c := by
    rcases Nat.even_or_odd c with ⟨w,hw⟩ | hw
    · apply False.elim
      apply notfull
      refine ⟨w,?_⟩
      rw [hw,Nat.mul_add] at eq
      omega
    · exact hw
  obtain ⟨a,ha,han⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have ne : n.primeFactors.Nonempty := ⟨a,ha.mem_primeFactors han (by omega)⟩
  let p := n.primeFactors.max' ne
  have mem : p ∈ n.primeFactors := Finset.max'_mem _ _
  have pp := Nat.prime_of_mem_primeFactors mem
  obtain ⟨m,em⟩ := Nat.dvd_of_mem_primeFactors mem
  have split : n = m*p := by simpa [Nat.mul_comm] using em
  have cop := Nat.coprime_of_squarefree_mul (split ▸ sq)
  have ms := (Nat.squarefree_mul_iff.mp (split ▸ sq)).2.1
  have md : m ∣ n := ⟨p,split⟩
  have mo := odd.of_dvd_nat md
  have mc : 4 ≤ m.primeFactors.card := by
    rw [split,cop.primeFactors_mul,pp.primeFactors] at bound
    have u := Finset.card_union_le m.primeFactors {p}
    simp only [Finset.card_singleton] at u
    omega
  have mc3 (three : 3 ∣ m) : 49 ≤ (m.primeFactors.erase 5).card := by
    have b := bound3 (three.trans md)
    rw [split, cop.primeFactors_mul, pp.primeFactors] at b
    have eq : (m.primeFactors ∪ {p}).erase 5 =
        m.primeFactors.erase 5 ∪ ({p} : Finset ℕ).erase 5 := by ext i; simp; tauto
    rw [eq] at b
    have cap := Finset.card_union_le (m.primeFactors.erase 5) (({p} : Finset ℕ).erase 5)
    have one := Finset.card_le_card (Finset.erase_subset 5 ({p} : Finset ℕ))
    simp only [Finset.card_singleton] at one
    omega
  have big : 2 < m := by
    by_contra! sm
    have one : m = 1 := by rcases mo with ⟨t, ht⟩; omega
    simp [one] at mc
  obtain ⟨dp,de,df,hf,quo,pdef⟩ := recover big pp cop (split ▸ eq)
  have top (q) (hq : q ∈ m.primeFactors) : q < p := by
    have inN := (Nat.prime_of_mem_primeFactors hq).mem_primeFactors
      ((Nat.dvd_of_mem_primeFactors hq).trans md) (by omega : n ≠ 0)
    refine lt_of_le_of_ne (Finset.le_max' _ _ inN) ?_
    intro e
    have pm : p ∣ m := e ▸ Nat.dvd_of_mem_primeFactors hq
    exact pp.not_dvd_one ((show m.gcd p=1 from cop) ▸ Nat.dvd_gcd pm (dvd_refl p))
  have three : 3 ≤ p := by
    have low := pp.two_le
    have po := odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors mem)
    by_contra! no
    have e : p=2 := by omega
    exact (by decide : ¬ Odd 2) (e ▸ po)
  have lim := cofactor_cutoff m p big mo three top
  let h := m.totient / 2
  let d := h*c-m
  have sm : d < h := by
    by_contra! no
    have u := Nat.mul_le_mul_right (p-1) no
    change d * (p-1) = m-1 at de
    rw [de] at u
    exact (not_lt_of_ge u) (by simpa [h,Nat.mul_comm] using lim)
  have pick := identify dp sm hf
  change d = h - m % h at pick
  have imp := exclude m big mo ms mc mc3
  change (h - m % h) ∣ m-1 → Odd ((m + (h - m % h)) / h) →
    (∀ q ∈ m.primeFactors, q < 1 + (m-1)/(h-m%h)) → ¬ (1+(m-1)/(h-m%h)).Prime at imp
  rw [←pick, ←pdef, quo] at imp
  exact imp df oc top pp

end OMA.R_oeis_a160595_R1_H2_R1

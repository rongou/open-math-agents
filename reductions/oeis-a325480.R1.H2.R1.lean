import OMAReductions.R_oeis_a325480_R1
import Mathlib.NumberTheory.SmoothNumbers

/-!
# Smooth numbers in runs with few prime divisors

Credit: @drobison00

Every prime at most n divides the product of n consecutive positive integers.
A prime exceeding n divides at most one of the terms. Thus any qualifying run
has at least π(n) entries whose prime factors are all at most n.

For n = 3 or 4, smooth entries have only the primes 2 and 3. Two consecutive
such entries have size at most 9, by considering powers of 2 and 3 modulo 80.
Division by a common factor handles distances two and three, proving the
listed upper bounds 16 and 24.

For lengths 5 through 20, either two smooth entries have distance at most two,
or the run has length 10 or 16 and the smooth entries occupy exactly the
offsets divisible by three. The latter assertion follows from packing the
offsets into intervals of length three on either side of each smooth entry.
-/

namespace OMA.R_oeis_a325480_R1_H2_R1

open OMA.S_oeis_a325480
open Finset
open scoped BigOperators
open Classical in
private noncomputable def offsets (m n : ℕ) := (range n).filter (fun j => m+j ∈ (n+1).smoothNumbers)

private lemma smooth_count {m n : ℕ} (hm : m ∈ S n) : n.primesLE.card ≤ (offsets m n).card := by
  classical
  obtain ⟨pos,cap⟩ := hm
  let D := ∏ j ∈ range n, (m+j)
  have dn : D ≠ 0 := prod_ne_zero_iff.2 fun _ _ => by omega
  have member {j p : ℕ} (hj : j<n) (hp : p.Prime) (hd : p∣m+j) : p∈D.primeFactors :=
    Nat.mem_primeFactors.2 ⟨hp,hd.trans (dvd_prod_of_mem (fun j => m+j) (mem_range.2 hj)),dn⟩
  have sub : n.primesLE ⊆ D.primeFactors := by
    intro p hp
    obtain ⟨pn,pr⟩ := Nat.mem_primesLE.1 hp
    have pp := pr.pos
    have rem := Nat.mod_lt m pp
    by_cases h : m%p=0
    · exact member (j:=0) (by omega) pr (by simpa using Nat.dvd_of_mod_eq_zero h)
    · have hd : p ∣ m + (p-m%p) := by
        refine ⟨m/p+1,?_⟩
        rw [Nat.mul_add,Nat.mul_one]
        have := Nat.mod_add_div m p
        omega
      exact member (by omega) pr hd
  let B := (range n).filter (fun j => m+j ∉ (n+1).smoothNumbers)
  have bad (j : ℕ) (hj : j∈B) : ∃ p : ℕ, p.Prime ∧ p∣m+j ∧ n<p := by
    obtain ⟨_,h⟩ := mem_filter.1 hj
    rw [Nat.mem_smoothNumbers'] at h
    push Not at h
    obtain ⟨p,pr,hd,gt⟩ := h
    exact ⟨p,pr,hd,by omega⟩
  let f (j : ℕ) := if hj : j∈B then (bad j hj).choose else 0
  have spec (j : ℕ) (hj : j∈B) : (f j).Prime ∧ f j ∣ m+j ∧ n < f j := by
    simpa [f,hj] using (bad j hj).choose_spec
  have cnt : B.card ≤ (D.primeFactors \ n.primesLE).card := by
    apply card_le_card_of_injOn f
    · intro j hj
      obtain ⟨pr,d,gt⟩ := spec j hj
      exact mem_sdiff.2 ⟨member (mem_range.1 (mem_filter.1 hj).1) pr d,
        fun h => (Nat.not_le_of_gt gt) (Nat.mem_primesLE.1 h).1⟩
    · intro i hi j hj he
      obtain ⟨_,di,gt⟩ := spec i hi
      obtain ⟨_,dj,_⟩ := spec j hj
      rw [←he] at dj
      have x := mem_range.1 (mem_filter.1 hi).1
      have y := mem_range.1 (mem_filter.1 hj).1
      rcases lt_trichotomy i j with lt|eq|lt
      · have d := Nat.dvd_sub dj di
        rw [show m+j-(m+i)=j-i by omega] at d
        have le := Nat.le_of_dvd (by omega : 0<j-i) d
        omega
      · exact eq
      · have d := Nat.dvd_sub di dj
        rw [show m+i-(m+j)=i-j by omega] at d
        have le := Nat.le_of_dvd (by omega : 0 < i-j) d
        omega
  have all : (offsets m n).card+B.card=n := by
    simpa [offsets,B] using card_filter_add_card_filter_not (s:=range n)
      (fun j => m+j ∈ (n+1).smoothNumbers)
  have hcap : D.primeFactors.card ≤ n := cap
  have ssize := card_le_card sub
  rw [card_sdiff_of_subset sub] at cnt
  omega

private lemma close_offsets {m n : ℕ} (hlo : 3≤n) (hhi : n≤20) (hm : m ∈ S n) :
    ∃ i ∈ offsets m n, ∃ j ∈ offsets m n, i < j ∧ j ≤ i + 3 := by
  have num : (n+3)/4 < n.primesLE.card := by interval_cases n <;> decide +kernel
  by_contra! no
  have le := card_le_card_of_injOn (s:=offsets m n) (t:=range ((n+3)/4)) (fun i => i/4)
    (by
      intro i hi
      have ui : i < n := mem_range.1 (mem_filter.1 hi).1
      exact mem_range.2 (show i/4 < (n+3)/4 by omega))
    (by
      intro i hi j hj eq
      change i/4 = j/4 at eq
      rcases lt_trichotomy i j with lt|e|lt
      · have d := no i hi j hj lt
        omega
      · exact e
      · have d := no j hj i hi lt
        omega)
  rw [card_range] at le
  have many := smooth_count hm
  omega

private lemma power_gap (k e : ℕ) (h : 2^k+1=3^e ∨ 3^e+1=2^k) : 2^k≤8 ∧ 3^e≤9 := by
  by_cases small : k≤3
  · have b := pow_le_pow_right₀ (by decide : 1≤(2:ℕ)) small
    norm_num at b
    omega
  have tw (t : ℕ) : 2^(t+4)%80=16 ∨ 2^(t+4)%80=32 ∨ 2^(t+4)%80=64 ∨ 2^(t+4)%80=48 := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [show t+1+4=(t+4)+1 by omega,pow_succ,Nat.mul_mod]
      rcases ih with h|h|h|h <;> rw [h] <;> decide
  have th (t : ℕ) : 3^t%80=1 ∨ 3^t%80=3 ∨ 3^t%80=9 ∨ 3^t%80=27 := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [pow_succ,Nat.mul_mod]
      rcases ih with h|h|h|h <;> rw [h] <;> decide
  have a := tw (k-4)
  rw [show k-4+4=k by omega] at a
  have b := th e
  omega

private lemma prime_choice {a : ℕ} (h : a ∈ Nat.smoothNumbers 4) {p : ℕ}
    (hp : p.Prime) (d : p∣a) : p=2 ∨ p=3 := by
  have s := Nat.mem_smoothNumbers'.1 h p hp d
  have big := hp.two_le
  omega

private lemma pure {a p q : ℕ} (hz : a ≠ 0) (h : ∀ r, r.Prime → r∣a → r=p ∨ r=q)
    (nd : ¬q∣a) : ∃ k : ℕ, a=p^k := by
  refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd hz ?_⟩
  intro r pr d
  exact (h r pr d).resolve_right (by rintro rfl; exact nd d)

private lemma consecutive_smooth {a b : ℕ} (ha : a ∈ Nat.smoothNumbers 4)
    (hb : b ∈ Nat.smoothNumbers 4) (adj : a+1=b ∨ b+1=a) : a≤9 ∧ b≤9 := by
  have odd_side {x y : ℕ} (hx : x ∈ Nat.smoothNumbers 4) (hy : y ∈ Nat.smoothNumbers 4)
      (odd : ¬2∣x) (one : x+1=y ∨ y+1=x) : x≤9 ∧ y≤9 := by
    obtain ⟨e,he⟩ := pure hx.1 (fun r pr d => (prime_choice hx pr d).symm) odd
    by_cases ez : e=0
    · simp [ez] at he
      omega
    have three : 3∣x := he ▸ dvd_pow_self 3 ez
    have nd : ¬3∣y := by omega
    obtain ⟨k,hk⟩ := pure hy.1 (fun r pr d => prime_choice hy pr d) nd
    have h := power_gap k e (by omega)
    omega
  by_cases xodd : ¬2∣a
  · exact odd_side ha hb xodd adj
  · have yodd : ¬2∣b := by omega
    have h := odd_side hb ha yodd adj.symm
    omega

private lemma short_two {a b : ℕ} (ha : a ∈ Nat.smoothNumbers 4) (hb : b ∈ Nat.smoothNumbers 4)
    (lt : a < b) (near : b ≤ a+2) : a ≤ 16 := by
  by_cases one : a+1=b
  · have close := consecutive_smooth ha hb (Or.inl one)
    omega
  have gap : a+2=b := by omega
  by_cases even : 2∣a
  · have e2 : 2∣b := by omega
    have half {x : ℕ} (hx : x ∈ Nat.smoothNumbers 4) (he : 2∣x) : x/2 ∈ Nat.smoothNumbers 4 := by
      apply Nat.mem_smoothNumbers'.2
      intro q pr dq
      exact Nat.mem_smoothNumbers'.1 hx q pr (dq.trans (Nat.div_dvd_of_dvd he))
    have near := consecutive_smooth (half ha even) (half hb e2) (Or.inl (by omega))
    omega
  · by_contra! large
    have three {x : ℕ} (hx : x ∈ Nat.smoothNumbers 4) (odd : ¬2∣x) (lo : 1<x) : 3∣x := by
      obtain ⟨e,eq⟩ := pure hx.1 (fun r pr d => (prime_choice hx pr d).symm) odd
      have ne : e ≠ 0 := by rintro rfl; simp at eq; omega
      exact eq ▸ dvd_pow_self 3 ne
    have x := three ha even (by omega)
    have y := three hb (by omega) (by omega)
    omega

private lemma three_bound {m : ℕ} (hm : m ∈ S 3) : m ≤ 16 := by
  obtain ⟨i,hi,j,hj,ij,_⟩ := close_offsets (by decide : 3≤3) (by decide) hm
  obtain ⟨ir,is⟩ := mem_filter.1 hi
  obtain ⟨jr,js⟩ := mem_filter.1 hj
  have iu : i<3 := mem_range.1 ir
  have ju : j<3 := mem_range.1 jr
  have b := short_two (a:=m+i) (b:=m+j) is js (by omega) (by omega)
  omega

private lemma four_bound {m : ℕ} (hm : m ∈ S 4) : m ≤ 24 := by
  obtain ⟨i,hi,j,hj,ij,gap⟩ := close_offsets (by decide : 3≤4) (by decide) hm
  have convert_smooth {x : ℕ} (hx : x ∈ Nat.smoothNumbers 5) : x ∈ Nat.smoothNumbers 4 := by
    apply Nat.mem_smoothNumbers'.2
    intro p pr d
    have up := Nat.mem_smoothNumbers'.1 hx p pr d
    by_contra! big
    have : p=4 := by omega
    norm_num [this] at pr
  have ha := convert_smooth (mem_filter.1 hi).2
  have hb := convert_smooth (mem_filter.1 hj).2
  by_cases close : j ≤ i+2
  · have b := short_two ha hb (by omega) (by omega)
    omega
  have eqn : m+i+3=m+j := by omega
  by_cases three : 3∣m+i
  · have three' : 3∣m+j := by omega
    have half {x : ℕ} (hx : x ∈ Nat.smoothNumbers 4) (he : 3∣x) : x/3 ∈ Nat.smoothNumbers 4 := by
      exact Nat.mem_smoothNumbers'.2 fun q pr dq =>
        Nat.mem_smoothNumbers'.1 hx q pr (dq.trans (Nat.div_dvd_of_dvd he))
    have near := consecutive_smooth (half ha three) (half hb three') (Or.inl (by omega))
    omega
  · by_contra! large
    have two {x : ℕ} (hx : x ∈ Nat.smoothNumbers 4) (nd : ¬3∣x) (lo : 1<x) : 2∣x := by
      obtain ⟨e,eq⟩ := pure hx.1 (fun r pr d => prime_choice hx pr d) nd
      have ne : e≠0 := by rintro rfl; simp at eq; omega
      exact eq ▸ dvd_pow_self 2 ne
    have x := two ha three (by omega)
    have y := two hb (by omega) (by omega)
    omega

private lemma rigid {m n : ℕ} (lo : 5≤n) (hi : n≤20) (hm : m∈S n)
    (spaced : ∀ i ∈ offsets m n, ∀ j ∈ offsets m n, i < j → i+2 < j) :
    (n=10 ∨ n=16) ∧
    offsets m n = (range n).filter (fun a => a%3=0) := by
  let T := offsets m n
  have lt {a : ℕ} (ha : a∈T) : a<n := mem_range.1 (mem_filter.1 ha).1
  have many : n.primesLE.card ≤ T.card := smooth_count hm
  have few := card_le_card_of_injOn (s:=T) (t:=range ((n+2)/3)) (fun i => i/3)
    (by intro i h; have := lt h; exact mem_range.2 (show i/3 < (n+2)/3 by omega))
    (by
      intro i h j h' e
      change i/3=j/3 at e
      rcases lt_trichotomy i j with ij|eq|ji
      · have := spaced i h j h' ij
        omega
      · exact eq
      · have := spaced j h' i h ji
        omega)
  rw [card_range] at few
  have cf : n.primesLE.card ≤ (n+2)/3 := many.trans few
  have cases : n=10 ∨ n=16 := by
    have table : ∀ t : Fin 21, 5≤t.val → t.val.primesLE.card ≤ (t.val+2)/3 →
        t.val=10 ∨ t.val=16 := by decide +kernel
    exact table ⟨n,by omega⟩ lo cf
  refine ⟨cases,?_⟩
  have sub : T ⊆ (range n).filter (fun a => a%3=0) := by
    intro a ha
    have al := lt ha
    refine mem_filter.2 ⟨mem_range.2 al,?_⟩
    have left := card_le_card_of_injOn (s:=T.filter (fun j => j≤a)) (t:=range (a/3+1))
      (fun j => (a-j)/3) (by
        intro j h
        obtain ⟨_,lt⟩ := mem_filter.1 h
        exact mem_range.2 (show (a-j)/3 < a/3+1 by omega))
      (by
        intro i h j hh e
        obtain ⟨t,u⟩ := mem_filter.1 h
        obtain ⟨s,v⟩ := mem_filter.1 hh
        change (a-i)/3=(a-j)/3 at e
        rcases lt_trichotomy i j with ij|eq|ji
        · have := spaced i t j s ij
          omega
        · exact eq
        · have := spaced j s i t ji
          omega)
    have right := card_le_card_of_injOn (s:=T.filter (fun j => ¬j≤a))
      (t:=range ((n-1-a)/3)) (fun j => (j-a)/3-1) (by
        intro j h
        obtain ⟨t,u⟩ := mem_filter.1 h
        have jl := lt t
        have d := spaced a ha j t (by omega)
        exact mem_range.2 (show (j-a)/3-1 < (n-1-a)/3 by omega))
      (by
        intro i h j hh e
        obtain ⟨t,u⟩ := mem_filter.1 h
        obtain ⟨s,v⟩ := mem_filter.1 hh
        have i3 := spaced a ha i t (by omega)
        have j3 := spaced a ha j s (by omega)
        change (i-a)/3-1=(j-a)/3-1 at e
        rcases lt_trichotomy i j with ij|eq|ji
        · have := spaced i t j s ij
          omega
        · exact eq
        · have := spaced j s i t ji
          omega)
    rw [card_range] at left right
    have count := card_filter_add_card_filter_not (s:=T) (fun j => j≤a)
    have exactcount : n.primesLE.card = (n-1)/3+1 := by rcases cases with rfl|rfl <;> decide
    rcases cases with rfl|rfl <;> omega
  apply eq_of_subset_of_card_le sub
  have same : ((range n).filter (fun a => a%3=0)).card = n.primesLE.card := by
    rcases cases with rfl|rfl <;> decide
  exact same.le.trans many

open Classical in
/-- A run containing two smooth entries at distance one or two. -/
def H1 : Prop := ∀ i m : ℕ, 2 ≤ i → i < 18 → m ∈ S (i+3) →
  (i+3).primesLE.card ≤ ((range (i+3)).filter
    (fun j => m+j ∈ (i+4).smoothNumbers)).card →
  (∃ a b : ℕ, a < b ∧ b < i+3 ∧ b ≤ a+2 ∧
    m+a ∈ (i+4).smoothNumbers ∧ m+b ∈ (i+4).smoothNumbers) →
  m ≤ terms.getD i 0

/-- Separated smooth entries force length ten or sixteen and occupy exactly
the offsets divisible by three. -/
def H2 : Prop := ∀ i m : ℕ, (i=7 ∨ i=13) → m ∈ S (i+3) →
  (∀ j < i+3, m+j ∈ (i+4).smoothNumbers ↔ j%3=0) →
  m ≤ terms.getD i 0

theorem main : H1 → H2 → OMA.R_oeis_a325480_R1.H2 := by
  intro close far i hi m hm
  by_cases first : i=0
  · subst i
    exact three_bound hm
  by_cases second : i=1
  · subst i
    exact four_bound hm
  by_cases near : ∃ a ∈ offsets m (i+3), ∃ b ∈ offsets m (i+3), a < b ∧ b ≤ a+2
  · obtain ⟨a,ha,b,hb,lt,dist⟩ := near
    exact close i m (by omega) hi hm (smooth_count hm) ⟨a,b,lt,
      mem_range.1 (mem_filter.1 hb).1,dist,(mem_filter.1 ha).2,(mem_filter.1 hb).2⟩
  · have spaced (a : ℕ) (ha : a∈offsets m (i+3)) (b : ℕ) (hb : b∈offsets m (i+3))
        (lt : a<b) : a+2 < b := by
      by_contra! d
      exact near ⟨a,ha,b,hb,lt,d⟩
    obtain ⟨idx,eq⟩ := rigid (by omega : 5 ≤ i+3) (by omega : i+3 ≤ 20) hm spaced
    apply far i m (by omega) hm
    intro j hj
    have iff := Finset.ext_iff.1 eq j
    simpa [offsets,hj] using iff

end OMA.R_oeis_a325480_R1_H2_R1

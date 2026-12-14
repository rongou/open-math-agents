import OMAStatements.S_oeis_a069803

/-!
# Consecutive palindromic primes and the decimal carry giving a gap of 110

Every five-digit prime palindrome has a non-palindromic next prime. For larger
prime palindromes, every pair less than 1000 apart is separated by exactly
110 and straddles a decimal carry. Sieving leaves eighteen pairs of leading prefix and exponent residue
across the nine prefixes in H1. H2 retains the
pairs separated by 1000 or more.

Credit: @i-qedaudit. The small tables, parity argument, and assembly of the
seven listed terms below use @loopstudioapp's merged R1, PR 90945. The
classification expands the fixed-gap example in @vovakirdan's desk note
791357. The classical list of possible differences of successive decimal
palindromes is OEIS A104459; the argument here also handles pairs of
palindromic primes without assuming consecutiveness among palindromes.
-/

namespace OMA.R_oeis_a069803_R2

open OMA.S_oeis_a069803

lemma next_unique {p q q' : ℕ} (h : IsNextPrime p q) (h' : IsNextPrime p q') : q = q' := by
  rcases lt_trichotomy q q' with hlt | heq | hgt
  · exact absurd h.1 (h'.2.2 q h.2.1 hlt)
  · exact heq
  · exact absurd h'.1 (h.2.2 q' h'.2.1 hgt)

lemma pal_primes : ∀ p < 1000, p.Prime → (Nat.digits 10 p).reverse = Nat.digits 10 p →
    p ∈ ([2, 3, 5, 7, 11, 101, 131, 151, 181, 191, 313, 353, 373, 383, 727, 757, 787, 797,
      919, 929] : List ℕ) := by
  decide +kernel

lemma next_table : ∀ t ∈ ([(2, 3), (3, 5), (5, 7), (7, 11), (11, 13), (101, 103), (131, 137),
    (151, 157), (181, 191), (191, 193), (313, 317), (353, 359), (373, 379), (383, 389),
    (727, 733), (757, 761), (787, 797), (797, 809), (919, 929), (929, 937)] : List (ℕ × ℕ)),
    t.2.Prime ∧ t.1 < t.2 ∧ ∀ r < t.2, t.1 < r → ¬ r.Prime := by
  decide +kernel

lemma bad_table : ∀ q ∈ ([13, 103, 137, 157, 193, 317, 359, 379, 389, 733, 761, 809, 937] :
    List ℕ), (Nat.digits 10 q).reverse ≠ Nat.digits 10 q := by
  decide +kernel

lemma good_table : ∀ q ∈ ([2, 3, 5, 7, 11, 181, 191, 787, 797, 919, 929] : List ℕ),
    (Nat.digits 10 q).reverse = Nat.digits 10 q ∧ q.Prime := by
  decide +kernel

lemma next_of_table {p q : ℕ} (h : (p, q) ∈ ([(2, 3), (3, 5), (5, 7), (7, 11), (11, 13),
    (101, 103), (131, 137), (151, 157), (181, 191), (191, 193), (313, 317), (353, 359),
    (373, 379), (383, 389), (727, 733), (757, 761), (787, 797), (797, 809), (919, 929),
    (929, 937)] : List (ℕ × ℕ))) : IsNextPrime p q := by
  obtain ⟨h1, h2, h3⟩ := next_table (p, q) h
  exact ⟨h1, h2, fun r hr1 hr2 => h3 r hr2 hr1⟩

lemma bad_next : ∀ p ∈ ([11, 101, 131, 151, 191, 313, 353, 373, 383, 727, 757, 797, 929] :
    List ℕ), ∃ q ∈ ([13, 103, 137, 157, 193, 317, 359, 379, 389, 733, 761, 809, 937] : List ℕ),
      (p, q) ∈ ([(2, 3), (3, 5), (5, 7), (7, 11), (11, 13),
    (101, 103), (131, 137), (151, 157), (181, 191), (191, 193), (313, 317), (353, 359),
    (373, 379), (383, 389), (727, 733), (757, 761), (787, 797), (797, 809), (919, 929),
    (929, 937)] : List (ℕ × ℕ)) ∧ (Nat.digits 10 q).reverse ≠ Nat.digits 10 q := by
  decide +kernel

lemma no_pal_next {p q : ℕ} (hm : p ∈ ([11, 101, 131, 151, 191, 313, 353, 373, 383, 727, 757,
    797, 929] : List ℕ)) (hq : IsNextPrime p q) : ¬ IsPalindrome q := by
  obtain ⟨q0, _, hpair, hnp⟩ := bad_next p hm
  rw [next_unique hq (next_of_table hpair)]
  exact hnp

lemma odd_len {n : ℕ} (hn : n.Prime) (h11 : n ≠ 11) (hpal : IsPalindrome n) :
    Odd (Nat.digits 10 n).length := by
  by_contra he
  rw [Nat.not_odd_iff_even] at he
  have h := Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq hpal) he
  rcases hn.eq_one_or_self_of_dvd 11 h with h' | h'
  · omega
  · exact h11 h'.symm

lemma len_eq_four {n : ℕ} (h1 : 1000 ≤ n) (h2 : n < 10 ^ 4) : (Nat.digits 10 n).length = 4 := by
  rw [Nat.digits_len 10 n (by norm_num) (by omega)]
  have : Nat.log 10 n = 3 := by
    rw [Nat.log_eq_iff (by norm_num)]
    constructor <;> simp <;> omega
  omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem five {p q : ℕ} (hl : 10000 ≤ p) (hu : p < 100000) (hp : p.Prime)
    (hpal : (Nat.digits 10 p).reverse = Nat.digits 10 p) (hpq : p < q)
    (hn : ∀ r : ℕ, p < r → r < q → ¬r.Prime)
    (hqpal : (Nat.digits 10 q).reverse = Nat.digits 10 q) : False := by
  let mirror (k : ℕ) : ℕ := 100*k + 10*(k/10%10) + k/100

  have shape {p : ℕ} (hl : 10000 ≤ p) (hu : p < 100000)
      (h : (Nat.digits 10 p).reverse = Nat.digits 10 p) : p = mirror (p / 100) := by
    have base : 1 < (10:ℕ) := by decide
    rw [Nat.digits_eq_cons_digits_div base (by omega : p ≠ 0),
        Nat.digits_eq_cons_digits_div base (by omega : p/10 ≠ 0),
        Nat.digits_eq_cons_digits_div base (by omega : p/10/10 ≠ 0),
        Nat.digits_eq_cons_digits_div base (by omega : p/10/10/10 ≠ 0),
        Nat.digits_eq_cons_digits_div base (by omega : p/10/10/10/10 ≠ 0)] at h
    have hz : p/10/10/10/10/10 = 0 := by omega
    simp [hz, Nat.digits_zero] at h
    have div100 (n : ℕ) : n / 100 = n / 10 / 10 := by rw [Nat.div_div_eq_div_mul]
    simp only [mirror, div100]
    omega

  let trials (n k d : ℕ) := (List.range k).all fun i => decide (¬ (d+i) ∣ n)

  have trials_spec (n k d : ℕ) :
      trials n k d = true ↔ ∀ t, d ≤ t → t < d+k → ¬t ∣ n := by
    simp only [trials, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · intro h t hd hu
      simpa only [Nat.add_sub_of_le hd] using h (t-d) (by omega)
    · intro h i hi
      exact h (d+i) (by omega) (by omega)

  let tested (n : ℕ) := trials n 316 2

  have tested_iff {n : ℕ} (hl : 318 ≤ n) (hu : n < 100000) :
      tested n = true ↔ n.Prime := by
    change trials n 316 2 = true ↔ n.Prime
    rw [trials_spec]
    constructor
    · intro h
      apply Nat.prime_def_le_sqrt.mpr
      refine ⟨by omega, fun m hm hsq => h m hm ?_⟩
      have hs := Nat.sqrt_le n
      have hm2 := Nat.mul_le_mul hsq hsq
      by_contra! hbig
      have hbad := Nat.mul_le_mul hbig hbig
      omega
    · intro hp t ht hhi ht'
      rcases hp.eq_one_or_self_of_dvd t ht' with h | h <;> omega

  let gap (p : ℕ) : Prop :=
    ∃ d : Fin 31, 0 < d.val ∧ p+d.val < 100000 ∧ tested (p+d.val) = true ∧
      ∀ j : Fin (d.val+1), 0 < j.val → p+j.val ≠ mirror ((p+j.val)/100)

  have chunks (b : Fin 10) : ∀ i : Fin 100,
      let k := 100*b.val+i.val
      100 ≤ k → tested (mirror k) = true → gap (mirror k) := by
    dsimp only [gap, tested, trials, mirror]
    fin_cases b <;> decide +kernel
  have hs := shape hl hu hpal
  let k := p/100
  have he : 100*(k/100)+k%100 = k := by omega
  have hw := chunks ⟨k/100, by dsimp [k]; omega⟩ ⟨k%100, by omega⟩
  change 100 ≤ 100*(k/100)+k%100 → tested (mirror (100*(k/100)+k%100)) = true →
      gap (mirror (100*(k/100)+k%100)) at hw
  rw [he] at hw
  change 100 ≤ p/100 → tested (mirror (p/100)) = true → gap (mirror (p/100)) at hw
  rw [← hs] at hw
  obtain ⟨d, hd, hu', ht, hnp⟩ := hw (by omega) ((tested_iff (by omega) hu).mpr hp)
  have hr := (tested_iff (by omega) hu').mp ht
  have hq : q ≤ p+d.val := by
    by_contra! hlt
    exact hn (p+d.val) (by omega) hlt hr
  have h := hnp ⟨q-p, by omega⟩ (by dsimp; omega)
  change p+(q-p) ≠ mirror ((p+(q-p))/100) at h
  rw [Nat.add_sub_of_le hpq.le] at h
  exact h (shape (by omega) (by omega) hqpal)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem short_pair {p q : ℕ} (hlarge : 100000 ≤ p) (h₁ : p < q) (h₂ : q < p+1000)
    (hpl : Odd (Nat.digits 10 p).length) (hql : Odd (Nat.digits 10 q).length)
    (hpo : Odd p) (hqo : Odd q)
    (hpal : (Nat.digits 10 p).reverse = Nat.digits 10 p)
    (hqpal : (Nat.digits 10 q).reverse = Nat.digits 10 q) :
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    q = p+110 ∧ ∃ a e : ℕ, 100 ≤ a ∧ a < 999 ∧ a%10 = 9 ∧ a/10%10 ≠ 9 ∧
      4 ≤ e ∧ Even e ∧ p = (a+1)*10^e-1000 + reverseThree a ∧
      q = (a+1)*10^e + reverseThree (a+1) := by
  let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
  change q = p+110 ∧ ∃ a e : ℕ, 100 ≤ a ∧ a < 999 ∧ a%10 = 9 ∧ a/10%10 ≠ 9 ∧
        4 ≤ e ∧ Even e ∧ p = (a+1)*10^e-1000 + reverseThree a ∧
        q = (a+1)*10^e + reverseThree (a+1)

  have reverseThree_mod (n : ℕ) : reverseThree (n%1000) = reverseThree n := by
    have h₁ : n%1000%10 = n%10 := Nat.mod_mod_of_dvd n (by decide)
    have h₂ : n%1000/10 = n/10%100 := Nat.mod_mul_right_div_self n 10 100
    have h₃ : (n/10%100)%10 = n/10%10 := Nat.mod_mod_of_dvd _ (by decide)
    have h₄ : n/10%100/10 = n/10/10%10 := Nat.mod_mul_right_div_self _ 10 10
    simp only [reverseThree, h₁, h₂, h₃, h₄, Nat.mod_mod]

  have involutive_table : ∀ i : Fin 1000, reverseThree (reverseThree i.val) = i.val := by
    dsimp only [reverseThree]
    decide +kernel

  have reverseThree_twice (n : ℕ) : reverseThree (reverseThree n) = n%1000 := by
    have h := involutive_table ⟨n%1000, by omega⟩
    simpa only [reverseThree_mod] using h

  have high_three {n : ℕ} (hn : 1000 ≤ n)
      (hpal : (Nat.digits 10 n).reverse = Nat.digits 10 n) :
      n / 10^((Nat.digits 10 n).length-3) = reverseThree n := by
    have ht : ((Nat.digits 10 n).take 3).reverse =
        (Nat.digits 10 n).drop ((Nat.digits 10 n).length-3) := by
      rw [List.reverse_take, hpal]
    rw [Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide : 2 ≤ 10), ← ht]
    have hb : 1 < (10:ℕ) := by decide
    rw [Nat.digits_eq_cons_digits_div hb (by omega : n ≠ 0),
        Nat.digits_eq_cons_digits_div hb (by omega : n/10 ≠ 0),
        Nat.digits_eq_cons_digits_div hb (by omega : n/10/10 ≠ 0)]
    simp [List.take, Nat.ofDigits, reverseThree]; ring

  have suffix {n : ℕ} (hn : 1000 ≤ n)
      (hpal : (Nat.digits 10 n).reverse = Nat.digits 10 n) :
      n%1000 = reverseThree (n / 10^((Nat.digits 10 n).length-3)) := by
    rw [high_three hn hpal, reverseThree_twice]

  have carry : ∀ a : Fin 999, reverseThree (a.val+1) < reverseThree a.val →
      reverseThree (a.val+1)+1000 = reverseThree a.val+110 ∨
      reverseThree (a.val+1)+1000 = reverseThree a.val+11 := by
    dsimp only [reverseThree]
    decide +kernel

  have reverseThree_lt (n : ℕ) : reverseThree n < 1000 := by
    unfold reverseThree
    omega

  have equal_lengths {p q : ℕ} (hpq : p ≤ q) (hupper : q ≤ 2*p)
      (hp : Odd (Nat.digits 10 p).length) (hq : Odd (Nat.digits 10 q).length) :
      (Nat.digits 10 p).length = (Nat.digits 10 q).length := by
    have hm := Nat.le_length_digits_le 10 p q hpq
    have hp' := Nat.lt_base_pow_length_digits (m:=p) (by decide : 1 < 10)
    have hu : q < 10^((Nat.digits 10 p).length+1) := by rw [pow_succ]; omega
    have h := (Nat.digits_length_le_iff (by decide : 1 < 10) q).mpr hu
    rcases hp with ⟨i,hi⟩
    rcases hq with ⟨j,hj⟩
    omega

  have carry_digits : ∀ a : Fin 999,
      reverseThree (a.val+1)+1000 = reverseThree a.val+110 →
      a.val%10 = 9 ∧ a.val/10%10 ≠ 9 := by
    dsimp only [reverseThree]
    decide +kernel
  let L := (Nat.digits 10 p).length
  have hL : 6 ≤ L := (Nat.lt_digits_length_iff (k:=5) (by decide : 1 < 10) p).mpr hlarge
  let k := 10^(L-6)
  have hbase : 10^(L-3) = 1000*k := by
    have he : L-3 = 3+(L-6) := by omega
    rw [he, pow_add]
    rfl
  let a := p/1000/k
  let b := q/1000/k
  have same := equal_lengths h₁.le (by omega) hpl hql
  have dp : p/10^((Nat.digits 10 p).length-3) = a := by
    change p/10^(L-3) = p/1000/k
    rw [hbase, Nat.div_div_eq_div_mul]
  have dq : q/10^((Nat.digits 10 q).length-3) = b := by
    rw [← same]
    change q/10^(L-3) = q/1000/k
    rw [hbase, Nat.div_div_eq_div_mul]
  have sp : p%1000 = reverseThree a := (suffix (by omega) hpal).trans (congrArg _ dp)
  have sq : q%1000 = reverseThree b := (suffix (by omega) hqpal).trans (congrArg _ dq)
  have hb : b < 1000 := by
    rw [← dq, high_three (by omega) hqpal]
    exact reverseThree_lt q
  have hlow : p/1000 ≤ q/1000 := by omega
  have hup : q/1000 ≤ p/1000+1 := by omega
  have hab : a ≤ b := Nat.div_le_div_right hlow
  have hba : b ≤ a+1 := calc
    b ≤ (p/1000+1)/k := Nat.div_le_div_right hup
    _ ≤ a+1 := by
      by_cases h : k ∣ p/1000+1
      · rw [Nat.succ_div_of_dvd h]
      · rw [Nat.succ_div_of_not_dvd h]; exact Nat.le_succ _
  have hquot : p/1000 < q/1000 := by
    by_contra! h
    have he : p/1000 = q/1000 := by omega
    have hs : a = b := congrArg (fun t : ℕ => t/k) he
    rw [hs, ← sq] at sp
    omega
  have hc : b = a+1 := by
    by_contra h
    have hs : a = b := by omega
    rw [hs, ← sq] at sp
    omega
  have hdrop : reverseThree (a+1) < reverseThree a := by
    rw [← hc, ← sp, ← sq]
    omega
  have h := carry ⟨a, by omega⟩ hdrop
  change reverseThree (a+1)+1000 = reverseThree a+110 ∨
      reverseThree (a+1)+1000 = reverseThree a+11 at h
  rw [← hc, ← sp, ← sq] at h
  have h110 : q = p+110 := by
    rcases hpo with ⟨i, hi⟩
    rcases hqo with ⟨j, hj⟩
    omega
  have hc110 : reverseThree (a+1)+1000 = reverseThree a+110 := by
    rw [← hc, ← sq, ← sp]
    omega
  have hD := carry_digits ⟨a, by omega⟩ hc110
  have hstep : q/1000 = p/1000+1 := by omega
  have hdk : k ∣ q/1000 := by
    by_contra hn
    rw [hstep] at hn
    have hz := Nat.succ_div_of_not_dvd hn
    have he : a = b := by
      change p/1000/k = q/1000/k
      rw [hstep, hz]
    omega
  have hprod : b*k = q/1000 := Nat.div_mul_cancel hdk
  have hscale : b*(1000*k) = 1000*(q/1000) := by
    calc
      b*(1000*k) = 1000*(b*k) := by ring
      _ = _ := by rw [hprod]
  have hlowA : 100 ≤ a := by
    rw [← dp]
    change 100 ≤ p/10^(L-3)
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    have hex : L-1 = 2+(L-3) := by omega
    have hg : 10^(L-1) ≤ p := (Nat.lt_digits_length_iff (by decide : 1 < 10) p).mp
      (show L-1 < L by omega)
    rw [hex, pow_add] at hg
    exact hg
  have hE : 4 ≤ L-3 ∧ Even (L-3) := by
    rcases hpl with ⟨i,hi⟩
    change (Nat.digits 10 p).length ≥ 6 at hL
    dsimp [L]
    exact ⟨by omega, i-1, by omega⟩
  refine ⟨h110, a, L-3, hlowA, by omega, hD.1, hD.2, hE.1, hE.2, ?_, ?_⟩
  · rw [← hc, hbase, hscale, ← sp]
    omega
  · rw [← hc, hbase, hscale, ← sq]
    omega

lemma coprime_from_large_prime {m u v : ℕ} (hm : 0 < m) (hu : u.Prime)
    (hlarge : m < u) (hc : u ≡ v [MOD m]) : Nat.Coprime v m := by
  change u%m = v%m at hc
  change Nat.gcd v m = 1
  rw [Nat.gcd_comm v m, Nat.gcd_rec m v, ← hc, ← Nat.gcd_rec m u, Nat.gcd_comm m u]
  exact hu.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hlarge) (Nat.le_of_dvd hm h))

set_option maxRecDepth 10000 in
theorem eligible {p q a e : ℕ} (hp : p.Prime) (hq : q.Prime) (hp0 : 330 < p) (hq0 : 330 < q)
    (ha : 100 ≤ a) (ha' : a < 999) (h9 : a%10 = 9) (ht : a/10%10 ≠ 9)
    (he : 4 ≤ e) (he' : Even e)
    (hpform : p = (a+1)*10^e-1000 + (fun n : ℕ => 100*(n%10)+10*(n/10%10)+n/10/10%10) a)
    (hqform : q = (a+1)*10^e + (fun n : ℕ => 100*(n%10)+10*(n/10%10)+n/10/10%10) (a+1)) :
    a ∈ ([139,169,319,349,379,709,739,919,949,979] : List ℕ) := by
  let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
  change p = (a+1)*10^e-1000 + reverseThree a at hpform
  change q = (a+1)*10^e + reverseThree (a+1) at hqform
  have table : ∀ v : Fin 999, 100 ≤ v.val → v.val%10 = 9 → v.val/10%10 ≠ 9 →
      Nat.Coprime ((v.val+1)*100+reverseThree v.val+320) 330 →
      Nat.Coprime ((v.val+1)*100+reverseThree (v.val+1)) 330 →
      v.val ∈ ([139,169,319,349,379,709,739,919,949,979] : List ℕ) := by
    dsimp only [reverseThree]
    decide +kernel
  have powers (k : ℕ) : 10^(2*(k+1)) ≡ 100 [MOD 330] := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 2*(k+1+1) = 2*(k+1)+2 by omega, pow_add]
      exact (ih.mul_right (10^2)).trans (by decide)
  have heq : 10^e ≡ 100 [MOD 330] := by
    obtain ⟨j,hj⟩ := he'
    have h : e = 2*(j-1+1) := by omega
    rw [h]
    exact powers _
  have hmod := heq.mul_left (a+1)
  apply table ⟨a,ha'⟩ ha h9 ht
  · apply coprime_from_large_prime (by decide : 0 < 330) hp hp0
    have hs : (1000:ℕ) ≤ 10^e :=
      le_trans (by decide : (1000:ℕ) ≤ 10^4) (Nat.pow_le_pow_right (by decide) he)
    have hmul : 10^e ≤ (a+1)*10^e := by
      simpa only [one_mul] using Nat.mul_le_mul_right (10^e) (show 1 ≤ a+1 by omega)
    calc
      p ≡ p+1320 [MOD 330] := (Nat.ModEq.refl p).add (by decide : 0 ≡ 1320 [MOD 330])
      _ = ((a+1)*10^e+reverseThree a)+320 := by omega
      _ ≡ ((a+1)*100+reverseThree a)+320 [MOD 330] := (hmod.add_right _).add_right _
  · apply coprime_from_large_prime (by decide : 0 < 330) hq hq0
    rw [hqform]
    exact hmod.add_right _

set_option maxRecDepth 10000 in
theorem screened_carry {p q a e : ℕ} (hp : p.Prime) (hq : q.Prime) (hp0 : 3367 < p) (hq0 : 3367 < q)
    (ha : a ∈ ([139,169,319,349,379,709,739,919,949,979] : List ℕ))
    (he : 4 ≤ e) (he' : Even e)
    (hpform : p = (a+1)*10^e-1000 + (fun n : ℕ => 100*(n%10)+10*(n/10%10)+n/10/10%10) a)
    (hqform : q = (a+1)*10^e + (fun n : ℕ => 100*(n%10)+10*(n/10%10)+n/10/10%10) (a+1)) :
    (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) := by
  let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
  change p = (a+1)*10^e-1000 + reverseThree a at hpform
  change q = (a+1)*10^e + reverseThree (a+1) at hqform
  have table : ∀ v ∈ ([139,169,319,349,379,709,739,919,949,979] : List ℕ), ∀ t : Fin 6,
      t.val%2 = 0 →
      Nat.Coprime ((v+1)*10^t.val+reverseThree v+2367) 3367 →
      Nat.Coprime ((v+1)*10^t.val+reverseThree (v+1)) 3367 →
      (v,t.val) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
        (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) := by
    dsimp only [reverseThree]
    decide +kernel
  have heq : 10^e ≡ 10^(e%6) [MOD 3367] := by
    have h : (10^6:ℕ) ≡ 1 [MOD 3367] := by decide
    calc
      10^e = 10^(e%6+6*(e/6)) := by rw [Nat.mod_add_div]
      _ = 10^(e%6)*(10^6)^(e/6) := by rw [pow_add, pow_mul]
      _ ≡ 10^(e%6)*1^(e/6) [MOD 3367] := (h.pow (e/6)).mul_left _
      _ = _ := by simp
  have hmod := heq.mul_left (a+1)
  have heven : e%6%2=0 := (Nat.mod_mod_of_dvd e (by decide : 2 ∣ 6)).trans (Nat.even_iff.mp he')
  apply table a ha ⟨e%6, by omega⟩ heven
  · apply coprime_from_large_prime (by decide : 0 < 3367) hp hp0
    have hs : (1000:ℕ) ≤ 10^e :=
      le_trans (by decide : (1000:ℕ) ≤ 10^4) (Nat.pow_le_pow_right (by decide) he)
    have hmul : 10^e ≤ (a+1)*10^e := by
      simpa only [one_mul] using Nat.mul_le_mul_right (10^e) (show 1 ≤ a+1 by omega)
    calc
      p ≡ p+3367 [MOD 3367] := (Nat.ModEq.refl p).add (by decide : 0 ≡ 3367 [MOD 3367])
      _ = ((a+1)*10^e+reverseThree a)+2367 := by omega
      _ ≡ ((a+1)*10^(e%6)+reverseThree a)+2367 [MOD 3367] := (hmod.add_right _).add_right _
  · apply coprime_from_large_prime (by decide : 0 < 3367) hq hq0
    rw [hqform]
    exact hmod.add_right _

/-- Short pairs are concentrated at one decimal carry. The exponent is even, and
sieving modulo 330 and 3367 leaves eighteen pairs of prefix and exponent class. -/
def H1 : Prop :=
  ∀ a e : ℕ, (a,e%6) ∈ ([(139,0),(139,2),(169,0),(169,4),(319,4),(349,2),(349,4),(379,0),
      (709,0),(709,2),(709,4),(739,0),(739,2),(739,4),(919,4),(949,0),(949,2),(949,4)] : List (ℕ×ℕ)) → 4 ≤ e →
    let reverseThree (n : ℕ) := 100*(n%10)+10*(n/10%10)+n/10/10%10
    let center := (a+1)*10^e
    let p := center-1000 + reverseThree a
    let q := center + reverseThree (a+1)
    p.Prime → q.Prime → ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q

/-- The other possible counterexamples have a gap of at least one thousand. -/
def H2 : Prop :=
  ∀ p q : ℕ, 100000 ≤ p → p+1000 ≤ q → q ≤ 2*p →
    p.Prime → q.Prime → IsPalindrome p → IsPalindrome q →
    ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069803.main := by
  intro h1 h2
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, hpal, q, hq, hqpal⟩
    by_cases hsmall : p < 1000
    · have hm := pal_primes p hsmall hp hpal
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | (simp; done)
        | exact absurd hqpal (no_pal_next (by simp) hq)
    · push_neg at hsmall
      have hp11 : p ≠ 11 := by omega
      have hlp := odd_len hp hp11 hpal
      have hp4 : 10 ^ 4 ≤ p := by
        by_contra hc
        push_neg at hc
        rw [len_eq_four hsmall hc] at hlp
        exact absurd hlp (by decide)
      obtain ⟨r, hr, hpr, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul p (by omega)
      have hq2 : q ≤ 2 * p := by
        by_contra hc
        push_neg at hc
        exact hq.2.2 r hpr (by omega) hr
      have hlq := odd_len hq.1 (by have := hq.2.1; omega) hqpal
      by_cases h5 : p < 10 ^ 5
      · exact (five hp4 h5 hp hpal hq.2.1 hq.2.2 hqpal).elim
      · push_neg at h5
        obtain ⟨r, hr, hpr, hrq⟩ : ∃ r : ℕ, r.Prime ∧ p < r ∧ r < q := by
          by_cases near : q < p+1000
          · obtain ⟨_,a,e,ha,ha',h9,ht,he,he',hpform,hqform⟩ :=
              short_pair h5 hq.2.1 near hlp hlq (hp.odd_of_ne_two (by omega))
                (hq.1.odd_of_ne_two (by have := hq.2.1; omega)) hpal hqpal
            have allowed := eligible hp hq.1 (by omega) (by have := hq.2.1; omega) ha ha' h9 ht he he' hpform hqform
            have residues := screened_carry hp hq.1 (by omega) (by have := hq.2.1; omega) allowed he he' hpform hqform
            have hw := h1 a e residues he
            dsimp only at hw
            rw [← hpform, ← hqform] at hw
            exact hw hp hq.1
          · exact h2 p q h5 (by omega) hq2 hp hq.1 hpal hqpal
        exact (hq.2.2 r hpr hrq hr).elim
  · intro h
    have hm : (p ∈ ([2, 3, 5, 7, 181, 787, 919] : List ℕ)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(good_table 2 (by simp)).2, (good_table 2 (by simp)).1, 3,
        next_of_table (by simp), (good_table 3 (by simp)).1⟩
    · exact ⟨(good_table 3 (by simp)).2, (good_table 3 (by simp)).1, 5,
        next_of_table (by simp), (good_table 5 (by simp)).1⟩
    · exact ⟨(good_table 5 (by simp)).2, (good_table 5 (by simp)).1, 7,
        next_of_table (by simp), (good_table 7 (by simp)).1⟩
    · exact ⟨(good_table 7 (by simp)).2, (good_table 7 (by simp)).1, 11,
        next_of_table (by simp), (good_table 11 (by simp)).1⟩
    · exact ⟨(good_table 181 (by simp)).2, (good_table 181 (by simp)).1, 191,
        next_of_table (by simp), (good_table 191 (by simp)).1⟩
    · exact ⟨(good_table 787 (by simp)).2, (good_table 787 (by simp)).1, 797,
        next_of_table (by simp), (good_table 797 (by simp)).1⟩
    · exact ⟨(good_table 919 (by simp)).2, (good_table 919 (by simp)).1, 929,
        next_of_table (by simp), (good_table 929 (by simp)).1⟩

end OMA.R_oeis_a069803_R2

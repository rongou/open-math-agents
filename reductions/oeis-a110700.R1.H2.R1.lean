import OMAReductions.R_oeis_a110700_R1

-- Reduction oeis-a110700.R1.H2.R1 of step oeis-a110700.R1.H2
-- Credit: @Eloitor

namespace OMA.R_oeis_a110700_R1_H2_R1

open Finset
open scoped Classical

/-
Sieve at L = 2^floor((n-3)/2). At power-of-two widths n+2 the
two-hole boundary is treated separately. For the other survivors
look at the prime divisors up to U = floor(sqrt(2^(n+3))).

The two inputs concern different statistics of the survivors.
The first measures distinct primes, ignoring multiplicity. The
second measures overlaps and needs no prime factorization.
-/

/-- Product bound for the distinct primes in the sieve window. -/
def H1 : Prop := ∀ n : ℕ, 62 ≤ n →
    let C₂ := ((range (n+2)).powersetCard 2).image
      (fun holes => 2^(n+2) - 1 - ∑ j ∈ holes, (2:ℕ)^j)
    let C₃ := ((range (n+3)).powersetCard 3).image
      (fun holes => 2^(n+3) - 1 - ∑ j ∈ holes, (2:ℕ)^j)
    let L : ℕ := 2^((n-3)/2)
    let U := (2^(n+3) : ℕ).sqrt
    let S := C₃.filter (fun q => Nat.gcd q L.factorial = 1 ∧
      ((∃ k : ℕ, n+2 = 2^k) → q ∉ C₂))
    (∀ q ∈ C₂, ¬ q.Prime) →
    let G := Nat.gcd (∏ q ∈ S, q) U.factorial
    (∏ p ∈ G.primeFactors, p) < L^(n*(n.sqrt-1))

/-- Few survivors share a nontrivial divisor with a smaller survivor. -/
def H2 : Prop := ∀ n : ℕ, 62 ≤ n →
    let C₂ := ((range (n+2)).powersetCard 2).image
      (fun holes => 2^(n+2) - 1 - ∑ j ∈ holes, (2:ℕ)^j)
    let C₃ := ((range (n+3)).powersetCard 3).image
      (fun holes => 2^(n+3) - 1 - ∑ j ∈ holes, (2:ℕ)^j)
    let L : ℕ := 2^((n-3)/2)
    let S := C₃.filter (fun q => Nat.gcd q L.factorial = 1 ∧
      ((∃ k : ℕ, n+2 = 2^k) → q ∉ C₂))
    (∀ q ∈ C₂, ¬ q.Prime) →
    (S.filter (fun q => ∃ r ∈ S, r < q ∧ 1 < Nat.gcd q r)).card ≤ (n-2)/2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/oeis-a346979.R1.lean#L134-L141 (via LTS Wiki)
theorem prime_of_coprime_factorial (n : ℕ) (hn : 2 ≤ n)
    (coprime : Nat.gcd n n.sqrt.factorialBinarySplitting = 1) : n.Prime := by
  apply Nat.prime_def_le_sqrt.mpr ⟨hn, ?_⟩
  intro d hd hs dvd
  rw [← Nat.factorial_eq_factorialBinarySplitting] at coprime
  have common := Nat.dvd_gcd dvd (Nat.dvd_factorial (by omega : 0 < d) hs)
  rw [coprime, Nat.dvd_one] at common
  omega
/-- Binary exponentiation with an explicit bit budget. -/
lemma power_check (p a k e : ℕ) (he : e < 2^k) :
    let f : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ g m => (g (m/2) ^ 2 * (if m % 2 = 0 then 1 else a)) % p) k
    (Nat.cast (f e : ℕ) : ZMod p) = (a : ZMod p)^e := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    subst e
    simp
  | succ k ih =>
    rw [pow_succ] at he
    dsimp only
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih (e/2) (by omega), ← pow_mul]
    split
    · rw [Nat.cast_one, mul_one, show e/2*2 = e by omega]
    · rw [← pow_succ, show e/2*2+1 = e by omega]

lemma factor_in_list (q : ℕ) (hq : q.Prime) (fs : List ℕ)
    (hf : ∀ r ∈ fs, Nat.Prime r) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => exact False.elim (hq.not_dvd_one hd)
  | cons r rs ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (hf r (by simp))).mp h
      simp [eq]
    · exact List.mem_cons_of_mem _ (ih (fun s hs => hf s (by simp [hs])) h)

/-- One Lucas certificate for the two-hole word with holes i and j. -/
lemma two_hole_prime (n i j a k : ℕ) (fs : List ℕ)
    (cert :
      let p := 2^(n+2) - 1 - (2^i + 2^j)
      let f : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
        (fun _ g m => (g (m/2) ^ 2 * (if m % 2 = 0 then 1 else a)) % p) k
      i < j ∧ j < n+2 ∧ 1 < p ∧ p < 2^k ∧ fs.prod = p-1 ∧ f (p-1) = 1 ∧
        fs.all (fun r => decide (2 ≤ r) && (Nat.gcd r r.sqrt.factorialBinarySplitting == 1) && (f ((p-1)/r) % p != 1)) = true) :
    ∃ q ∈ ((range (n+2)).powersetCard 2).image
      (fun holes => 2^(n+2) - 1 - ∑ j ∈ holes, (2:ℕ)^j), Nat.Prime q := by
  let p := 2^(n+2) - 1 - (2^i + 2^j)
  let f : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ g m => (g (m/2) ^ 2 * (if m % 2 = 0 then 1 else a)) % p) k
  obtain ⟨hij,hj,hp,hb,hprod,he,hf⟩ := cert
  change 1 < p at hp
  change p < 2^k at hb
  change f (p-1) = 1 at he
  have facts (r : ℕ) (hr : r ∈ fs) : r.Prime ∧ f ((p-1)/r) % p ≠ 1 := by
    have hh := List.all_eq_true.mp hf r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hh
    exact ⟨prime_of_coprime_factorial r hh.1.1 hh.1.2,hh.2⟩
  refine ⟨p, mem_image.mpr ⟨{i,j},mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩,?_⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    exact mem_range.mpr (by omega)
  · simp [hij.ne]
  · simp [hij.ne,p]
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [← power_check p a k (p-1) (by omega)]
    change (Nat.cast (f (p-1) : ℕ) : ZMod p) = 1
    rw [he,Nat.cast_one]
  intro q hq hd eq
  have hmem := factor_in_list q hq fs (fun r hr => (facts r hr).1) (by rw [hprod]; exact hd)
  have hc : (Nat.cast (f ((p-1)/q) : ℕ) : ZMod p) = 1 :=
    (power_check p a k ((p-1)/q) ((Nat.div_le_self (p-1) q).trans_lt (by omega : p-1 < 2^k))).trans eq
  have : Fact (1 < p) := ⟨hp⟩
  apply (facts q hmem).2
  simpa only [ZMod.val_natCast, ZMod.val_one] using congrArg ZMod.val hc

/- For every other weight through 61 a two-hole prime exists. -/
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
lemma small_witness (n : ℕ) (hn : 24 < n) (hh : n ≤ 61) (hne : n ≠ 30) :
    ∃ q ∈ ((range (n+2)).powersetCard 2).image
      (fun holes => 2^(n+2) - 1 - ∑ j ∈ holes, (2:ℕ)^j), Nat.Prime q := by
  interval_cases n
  · exact two_hole_prime 25 16 18 5 64 [2,43,991,1571] (by decide +kernel)
  · exact two_hole_prime 26 13 21 11 64 [2,5,23,613,1889] (by decide +kernel)
  · exact two_hole_prime 27 2 18 2 64 [2,67,1699,2357] (by decide +kernel)
  · exact two_hole_prime 28 2 20 2 64 [2,3,3,181,337,977] (by decide +kernel)
  · exact two_hole_prime 29 8 10 5 64 [2,281,1319,2897] (by decide +kernel)
  · exact False.elim (hne rfl)
  · exact two_hole_prime 31 15 22 3 64 [2,3,3,71,79,277,307] (by decide +kernel)
  · exact two_hole_prime 32 19 25 5 64 [2,59,269,727,743] (by decide +kernel)
  · exact two_hole_prime 33 2 10 2 64 [2,421,2347,17387] (by decide +kernel)
  · exact two_hole_prime 34 10 30 6 64 [2,3,3,37,43,83,149,191] (by decide +kernel)
  · exact two_hole_prime 35 4 22 19 64 [2,5,5,13,37,103,109,509] (by decide +kernel)
  · exact two_hole_prime 36 5 17 7 64 [2,1697,8147,9941] (by decide +kernel)
  · exact two_hole_prime 37 1 2 11 64 [2,2,2,3,3,3,5,7,13,19,37,73,109] (by decide +kernel)
  · exact two_hole_prime 38 20 36 3 64 [2,3,3,11,347,3733,4019] (by decide +kernel)
  · exact two_hole_prime 39 2 26 2 64 [2,6173,12979,13723] (by decide +kernel)
  · exact two_hole_prime 40 15 19 5 64 [2,101,103,151,401,3491] (by decide +kernel)
  · exact two_hole_prime 41 24 33 3 64 [2,3,3,5039,9803,9883] (by decide +kernel)
  · exact two_hole_prime 42 31 35 7 64 [2,79,821,1423,95107] (by decide +kernel)
  · exact two_hole_prime 43 28 40 11 64 [2,479,821,4409,9829] (by decide +kernel)
  · exact two_hole_prime 44 13 33 11 64 [2,19,9277,11503,17351] (by decide +kernel)
  · exact two_hole_prime 45 27 32 5 64 [2,3,3,3,3,71,79,211,499,1471] (by decide +kernel)
  · exact two_hole_prime 46 11 27 7 64 [2,17,17,31,137,10159,11287] (by decide +kernel)
  · exact two_hole_prime 47 15 30 3 64 [2,3,3,3,3,181,1063,3433,5261] (by decide +kernel)
  · exact two_hole_prime 48 2 16 2 64 [2,3,3,293,1301,3907,41999] (by decide +kernel)
  · exact two_hole_prime 49 8 33 11 64 [2,3,11,59,251,659,863,4051] (by decide +kernel)
  · exact two_hole_prime 50 18 42 3 64 [2,3,41,41,107,54833,76031] (by decide +kernel)
  · exact two_hole_prime 51 23 46 7 64 [2,3,3,11,11,13,13,41,61,139,211,331] (by decide +kernel)
  · exact two_hole_prime 52 29 43 5 64 [2,7,11,97,541,743,1601,1873] (by decide +kernel)
  · exact two_hole_prime 53 21 52 3 64 [2,3,271,10337,42929,43691] (by decide +kernel)
  · exact two_hole_prime 54 5 53 7 64 [2,5,11,4657,15313,8037641] (by decide +kernel)
  · exact two_hole_prime 55 8 33 3 64 [2,3,139,179,229,1021,1523,2711] (by decide +kernel)
  · exact two_hole_prime 56 36 38 5 64 [2,3,3,11,107,389,787,5399,8231] (by decide +kernel)
  · exact two_hole_prime 57 2 22 2 64 [2,127,34157,101113,657127] (by decide +kernel)
  · exact two_hole_prime 58 4 32 3 64 [2,3,7,13,349,1291,61927,75679] (by decide +kernel)
  · exact two_hole_prime 59 18 48 31 64 [2,5,5,13,19,19,41,61,991,1321,3001] (by decide +kernel)
  · exact two_hole_prime 60 25 29 7 64 [2,2309,18503,59447,907891] (by decide +kernel)
  · exact two_hole_prime 61 40 57 6 64 [2,3,3,3,487,50723,64577,105401] (by decide +kernel)

lemma balanced_sieve (u v L U : ℕ) (hu : u.Prime) (hv : v.Prime)
    (h : u ≤ v) (hl : L < u) (hh : u ≤ U) :
    Nat.gcd (u*v) L.factorial = 1 ∧ 1 < Nat.gcd (u*v) U.factorial := by
  have cop (r : ℕ) (hr : r.Prime) (lr : L < r) : Nat.Coprime r L.factorial :=
    hr.coprime_iff_not_dvd.mpr (fun d => lr.not_ge (hr.dvd_factorial.mp d))
  refine ⟨(cop u hu hl).mul_left (cop v hv (hl.trans_le h)), ?_⟩
  exact hu.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hu.pos hv.pos))
    (Nat.dvd_gcd (dvd_mul_right _ _) (Nat.dvd_factorial hu.pos hh)))

/-- Even with leading zeroes a word with n set bits has length at least n. -/
lemma word_lower {n q : ℕ} (h : (Nat.digits 2 q).count 1 = n) (hn : 0 < n) :
    2^(n-1) ≤ q := by
  have hle : n ≤ (Nat.digits 2 q).length := by rw [← h]; exact List.count_le_length
  by_contra! hlt
  have := (Nat.digits_length_le_iff (by decide : 1 < 2) q).mpr hlt
  omega

lemma sum_rec (n : ℕ) (g : ℕ → ℕ) :
    (∑ i ∈ range n, g i) =
      Nat.rec (motive := fun _ => ℕ) 0 (fun i a => a + g i) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]

lemma ordered_three {s : Finset ℕ} (hs : s.card = 3) :
    ∃ i j k : ℕ, i < j ∧ j < k ∧ s = {i,j,k} := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hs
  rcases lt_or_gt_of_ne hab with ab | ba
  · rcases lt_or_gt_of_ne hbc with bc | cb
    · exact ⟨a,b,c,ab,bc,rfl⟩
    rcases lt_or_gt_of_ne hac with ac | ca
    · exact ⟨a,c,b,ac,cb,by ext; simp; tauto⟩
    · exact ⟨c,a,b,ca,ab,by ext; simp; tauto⟩
  · rcases lt_or_gt_of_ne hac with ac | ca
    · exact ⟨b,a,c,ba,ac,by ext; simp; tauto⟩
    rcases lt_or_gt_of_ne hbc with bc | cb
    · exact ⟨b,c,a,bc,ca,by ext; simp; tauto⟩
    · exact ⟨c,b,a,cb,ba,by ext; simp; tauto⟩

/-- Count a filtered image by summing any majorant over ordered hole triples. -/
lemma triple_count (N : ℕ) (P : ℕ → Prop) (b : ℕ → ℕ)
    (valid : ∀ q ∈ ((range N).powersetCard 3).image
      (fun holes => 2^N - 1 - ∑ j ∈ holes, (2:ℕ)^j), P q → 1 ≤ b q) :
    ((((range N).powersetCard 3).image
      (fun holes => 2^N - 1 - ∑ j ∈ holes, (2:ℕ)^j)).filter P).card ≤
    ∑ k ∈ range N, ∑ j ∈ range k, ∑ i ∈ range j,
      b (2^N - 1 - (2^i + 2^j + 2^k)) := by
  let C := ((range N).powersetCard 3).image
      (fun holes => 2^N - 1 - ∑ j ∈ holes, (2:ℕ)^j)
  let A := (range N).sigma (fun k => (range k).sigma (fun j => range j))
  let f : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℕ := fun x =>
    2^N - 1 - (2^x.2.2 + 2^x.2.1 + 2^x.1)
  have sub : C.filter P ⊆ A.image f := by
    intro q hq
    obtain ⟨s,hs,rfl⟩ := mem_image.mp (mem_filter.mp hq).1
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
    obtain ⟨i,j,k,ij,jk,rfl⟩ := ordered_three sz
    refine mem_image.mpr ⟨⟨k,j,i⟩, ?_, ?_⟩
    · have hk := sub (show k ∈ ({i,j,k} : Finset ℕ) by simp)
      simp [A,hk,ij,jk]
    · simp [f,ij.ne,jk.ne,(ij.trans jk).ne,add_assoc]
  calc
    _ = ∑ _q ∈ C.filter P, (1:ℕ) := by simp [C]
    _ ≤ ∑ q ∈ C.filter P, b q :=
      sum_le_sum fun q h => valid q (mem_filter.mp h).1 (mem_filter.mp h).2
    _ ≤ ∑ q ∈ A.image f, b q := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ x ∈ A, b (f x) := by
      have hm : ∀ x ∈ A, f x ∈ A.image f := fun _ hx => mem_image_of_mem _ hx
      rw [← sum_fiberwise_of_maps_to hm (fun x => b (f x))]
      refine sum_le_sum fun y hy => ?_
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact single_le_sum (f := fun z => b (f z)) (fun _ _ => Nat.zero_le _)
        (mem_filter.mpr ⟨hx,rfl⟩)
    _ = _ := by simp only [A, sum_sigma, f]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32000 in
lemma count30 :
    let count := fun (n : ℕ) (g : ℕ → ℕ) =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun i a => a + g i) n
    let low := Nat.factorialBinarySplitting 11585
    let high := Nat.factorialBinarySplitting 92681
    count 33 (fun k => count k (fun j => count j (fun i =>
      let q := 8589934591 - (2^i + 2^j + 2^k)
      if Nat.gcd q low = 1 then
        if q < 4 * (Nat.gcd q high)^2 then 1 else 0
      else 0))) = 45 := by
  decide +kernel

/-- The factor test retains only 45 out of the 5456 triples. -/
lemma exceptional30 :
    let C := ((range (30+3)).powersetCard 3).image
      (fun holes => 2^(30+3) - 1 - ∑ j ∈ holes, (2:ℕ)^j)
    (C.filter (fun q => ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u ≤ v ∧
      v < 4*u ∧ u*v = q)).card ≤ 45 := by
  let low := Nat.factorialBinarySplitting 11585
  let high := Nat.factorialBinarySplitting 92681
  let b := fun q : ℕ => if Nat.gcd q low = 1 then
    if q < 4 * (Nat.gcd q high)^2 then 1 else 0
    else 0
  refine (triple_count 33 _ b ?_).trans ?_
  · rintro q hq ⟨u,v,hu,hv,hle,hlt,rfl⟩
    obtain ⟨hw,hhi⟩ := OMA.R_oeis_a110700_R1.small_mask_witness
      (n := 30) (t := 3) (by decide) hq
    have hlo := word_lower hw (by decide)
    have left : 11585 < u := by
      by_contra! h
      have := Nat.mul_le_mul h (show v ≤ 4*11585 by omega)
      norm_num at hlo this
      omega
    have right : u ≤ 92681 := by
      by_contra! h
      have := Nat.mul_le_mul (show 92682 ≤ u by omega) (show 92682 ≤ v by omega)
      norm_num at hhi this
      omega
    have cop := (balanced_sieve u v _ _ hu hv hle left right).1
    have le : u ≤ Nat.gcd (u*v) high := by
      apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hu.pos hv.pos))
      unfold high
      rw [← Nat.factorial_eq_factorialBinarySplitting]
      exact Nat.dvd_gcd (dvd_mul_right _ _) (Nat.dvd_factorial hu.pos right)
    have hit : u*v < 4 * (Nat.gcd (u*v) high)^2 := by
      calc
        _ < u*(4*u) := Nat.mul_lt_mul_of_pos_left hlt hu.pos
        _ = 4*u^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
    rw [Nat.factorial_eq_factorialBinarySplitting] at cop
    change Nat.gcd (u*v) low = 1 at cop
    unfold b
    rw [if_pos cop,if_pos hit]
  · simp only [sum_rec]
    exact count30.le

/-- For a difference d inside a width w that is a power of two, isolate
its two-part a. Unless d spans half the word, a is at most w/4. -/
lemma half_or_small {d w : ℕ} (hw : ∃ k : ℕ, w = 2^k)
    (hd : 0 < d) (hlt : d < w) (hne : d ≠ w/2) :
    ∃ a b : ℕ, d = a*b ∧ Odd b ∧ 2*a ∣ w ∧ 4*a ≤ w := by
  obtain ⟨k,rfl⟩ := hw
  obtain ⟨i,b,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  have hi : 2^i ≤ d := by
    exact Nat.le_of_dvd hd ⟨b,eq⟩
  have ik : i < k := (pow_lt_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp (hi.trans_lt hlt)
  have ik' : i+2 ≤ k := by
    by_contra! h
    have e : k = i+1 := by omega
    rw [e,pow_succ] at hlt hne
    obtain ⟨j,hb⟩ := odd
    have : b < 2 := Nat.lt_of_mul_lt_mul_left (by rw [← eq]; exact hlt : 2^i*b < 2^i*2)
    rw [show b = 1 by omega,mul_one] at eq
    omega
  refine ⟨2^i,b,eq,odd,?_,?_⟩
  · rw [mul_comm,← pow_succ]
    exact pow_dvd_pow _ ik
  · simpa only [pow_add,show (2:ℕ)^2 = 4 by decide,mul_comm (2^i) 4] using
      Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ik'

lemma fermat_factor (x m : ℕ) (hm : Odd m) : x + 1 ∣ x^m + 1 := by
  simpa using hm.nat_add_dvd_pow_add_pow x 1

/-- A common Fermat divisor of the full mask and the two deleted bits. -/
lemma edge_factor (i a b w : ℕ) (odd : Odd b) (hw : 2*a ∣ w) :
    2^a + 1 ∣ 2^w - 1 - (2^i + 2^(i+a*b)) := by
  apply Nat.dvd_sub
  · apply dvd_trans _ (Nat.pow_sub_one_dvd_pow_sub_one 2 hw)
    rw [mul_comm 2 a,pow_mul]
    have h : 0 < 2^a := by positivity
    refine ⟨2^a-1, ?_⟩
    rw [Nat.mul_sub, mul_one, add_mul, one_mul, pow_two]
    omega
  · rw [pow_add, pow_mul, ← mul_one (2^i), mul_assoc, one_mul, ← mul_add, add_comm 1]
    exact dvd_mul_of_dvd_right (fermat_factor _ _ odd) _

/-- Among the two-hole words of power-of-two width, at most half the
width can survive removal of small prime factors. Only opposite holes
can survive and the lower hole determines the word. -/
lemma boundary (n : ℕ) (hn : 24 < n) (hw : ∃ k : ℕ, n+2 = 2^k) :
    let C := ((range (n+2)).powersetCard 2).image
      (fun holes => 2^(n+2) - 1 - ∑ j ∈ holes, (2:ℕ)^j)
    (C.filter (fun q => Nat.gcd q (2^((n-3)/2)).factorial = 1)).card ≤ (n+2)/2 := by
  let w := n+2
  let f := fun i : ℕ => 2^w - 1 - (2^i + 2^(i+w/2))
  refine le_trans (card_le_card (t := (range (w/2)).image f) ?_)
    (card_image_le.trans (card_range _).le)
  intro q hq
  obtain ⟨hm,hcop⟩ := mem_filter.mp hq
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
  have sorted : ∃ i j : ℕ, i < j ∧ s = {i,j} := by
    obtain ⟨x,y,h,rfl⟩ := card_eq_two.mp sz
    rcases lt_or_gt_of_ne h with h | h
    · exact ⟨x,y,h,rfl⟩
    · exact ⟨y,x,h,pair_comm _ _⟩
  obtain ⟨i,j,ij,rfl⟩ := sorted
  have jw : j < w := mem_range.mp (sub (by simp))
  simp only [sum_insert (by simpa using ij.ne : i ∉ ({j} : Finset ℕ)),sum_singleton] at hcop ⊢
  by_cases e : j-i = w/2
  · have even : 2 ∣ w := by
      obtain ⟨k,hk⟩ := hw
      have hk' : k ≠ 0 := by intro h; rw [h,pow_zero] at hk; omega
      unfold w; rw [hk]; exact dvd_pow_self 2 hk'
    refine mem_image.mpr ⟨i,mem_range.mpr (by omega),?_⟩
    unfold f
    rw [show i+w/2 = j by omega]
  obtain ⟨a,b,eq,hb,div,le⟩ := half_or_small (w := w) hw (by omega : 0 < j-i) (by omega) e
  have hj : j = i+a*b := by omega
  have ha : a+1 ≤ (n-3)/2 := by unfold w at le; omega
  have small : 2^a + 1 ≤ 2^((n-3)/2) := by
    have he := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ha
    rw [pow_succ] at he
    have : 0 < 2^a := by positivity
    omega
  have hd := Nat.dvd_gcd (edge_factor i a b w hb div) (Nat.dvd_factorial (by positivity) small)
  rw [← hj] at hd
  change Nat.gcd (2^w - 1 - (2^i + 2^j)) _ = 1 at hcop
  rw [hcop] at hd
  have := Nat.dvd_one.mp hd
  have : 0 < 2^a := by positivity
  omega

lemma in_window (n u v : ℕ) (hn : 24 < n)
    (hu : u.Prime) (hv : v.Prime) (h : u ≤ v) (ratio : v < 4*u)
    (lo : 2^(n-1) ≤ u*v) (hi : u*v < 2^(n+3)) :
    let L : ℕ := 2^((n-3)/2)
    let U := (2^(n+3) : ℕ).sqrt
    Nat.gcd (u*v) L.factorial = 1 ∧ 1 < u*v ∧ L < (u*v).minFac ∧ (u*v).minFac ≤ U := by
  intro L U
  have left : L < u := by
    by_contra! hle
    have hc : u*v < 2^(n-1) := by
      calc
        _ < u*(4*u) := Nat.mul_lt_mul_of_pos_left ratio hu.pos
        _ ≤ L*(4*L) := Nat.mul_le_mul hle (Nat.mul_le_mul_left _ hle)
        _ = 2^(((n-3)/2)*2+2) := by
          unfold L
          rw [pow_add, pow_mul]
          ring
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
    exact lo.not_gt hc
  have right : u ≤ U := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ h).trans hi.le)
  have hc := (balanced_sieve u v L U hu hv h left right).1
  have pos : 1 < u*v := hu.one_lt.trans_le (Nat.le_mul_of_pos_right _ hv.pos)
  refine ⟨hc,pos,?_,(Nat.minFac_le_of_dvd hu.two_le (dvd_mul_right _ _)).trans right⟩
  by_contra! bad
  have d := Nat.dvd_gcd (Nat.minFac_dvd (u*v)) (Nat.dvd_factorial (Nat.minFac_pos _) bad)
  rw [hc] at d
  exact (Nat.minFac_prime pos.ne').not_dvd_one d

/-- For words with no earlier common factor, the least factors are
distinct. Their product is part of the squarefree kernel of G. -/
lemma window_count (S : Finset ℕ) (L U m : ℕ) (hL : 0 < L)
    (mass : (∏ p ∈ (Nat.gcd (∏ q ∈ S, q) U.factorial).primeFactors, p) < L^m) :
    let E := S.filter (fun q => ∃ r ∈ S, r < q ∧ 1 < Nat.gcd q r)
    let T := S.filter (fun q => 1 < q ∧ L < q.minFac ∧ q.minFac ≤ U)
    T.card < m + E.card := by
  intro E T
  let A := T \ E
  let G := Nat.gcd (∏ q ∈ S, q) U.factorial
  have good (q : ℕ) (hq : q ∈ A) : q ∈ S ∧ 1 < q ∧ L < q.minFac ∧ q.minFac ≤ U :=
    mem_filter.mp (mem_sdiff.mp hq).1
  have unique (q r : ℕ) (hq : q ∈ A) (hr : r ∈ A) (lt : r < q)
      (eq : q.minFac = r.minFac) : False := by
    have d := Nat.dvd_gcd (Nat.minFac_dvd q) (show q.minFac ∣ r by rw [eq]; exact Nat.minFac_dvd r)
    have le := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left r (by have := (good q hq).2.1; omega)) d
    exact (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨(good q hq).1,r,(good r hr).1,lt,
      (Nat.minFac_prime (good q hq).2.1.ne').one_lt.trans_le le⟩)
  have inj : Set.InjOn Nat.minFac (A : Set ℕ) := by
    intro q hq r hr eq
    exact le_antisymm (le_of_not_gt fun h => unique q r hq hr h eq)
      (le_of_not_gt fun h => unique r q hr hq h eq.symm)
  have sub : A.image Nat.minFac ⊆ G.primeFactors := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨hs,hq',_,hu⟩ := good q hq
    have hd : q ∣ ∏ r ∈ S, r := dvd_prod_of_mem (fun r => r) hs
    have pos : 0 < G := Nat.gcd_pos_of_pos_right _ (Nat.factorial_pos _)
    exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hq'.ne',
      Nat.dvd_gcd ((Nat.minFac_dvd q).trans hd) (Nat.dvd_factorial (Nat.minFac_pos q) hu),pos.ne'⟩
  have lower : L^A.card ≤ ∏ p ∈ G.primeFactors, p := by
    calc
      _ = ∏ _p ∈ A.image Nat.minFac, L := by rw [prod_const,card_image_of_injOn inj]
      _ ≤ ∏ p ∈ A.image Nat.minFac, p := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
        exact (good q hq).2.2.1.le
      _ ≤ _ := prod_le_prod_of_subset_of_one_le sub (fun _ _ => Nat.zero_le _)
        (fun p hp _ => (Nat.mem_primeFactors.mp hp).1.one_le)
  have hcard : A.card < m := by
    by_contra! h
    exact mass.not_ge ((Nat.pow_le_pow_right hL h).trans lower)
  have sub' : T ⊆ A ∪ E := by
    intro q hq
    by_cases h : q ∈ E
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hq,h⟩)
  exact lt_of_le_of_lt ((card_le_card sub').trans (card_union_le _ _))
    (Nat.add_lt_add_right hcard _)

lemma large_case (h1 : H1) (h2 : H2) (n : ℕ) (hn : 62 ≤ n) :
    let C₂ := ((range (n+2)).powersetCard 2).image
      (fun holes => 2^(n+2) - 1 - ∑ j ∈ holes, (2:ℕ)^j)
    let C₃ := ((range (n+3)).powersetCard 3).image
      (fun holes => 2^(n+3) - 1 - ∑ j ∈ holes, (2:ℕ)^j)
    (∀ q ∈ C₂, ¬ q.Prime) →
    (C₃.filter (fun q => ∃ u v : ℕ,
      u.Prime ∧ v.Prime ∧ u ≤ v ∧ v < 4*u ∧ u*v = q)).card < n*n.sqrt := by
  intro C₂ C₃ hfail
  let L : ℕ := 2^((n-3)/2)
  let U := (2^(n+3) : ℕ).sqrt
  let S := C₃.filter (fun q => Nat.gcd q L.factorial = 1 ∧
      ((∃ k : ℕ, n+2 = 2^k) → q ∉ C₂))
  let B := C₂.filter (fun q => Nat.gcd q L.factorial = 1 ∧ ∃ k : ℕ, n+2 = 2^k)
  let E := S.filter (fun q => ∃ r ∈ S, r < q ∧ 1 < Nat.gcd q r)
  let T := S.filter (fun q => 1 < q ∧ L < q.minFac ∧ q.minFac ≤ U)
  have he : E.card ≤ (n-2)/2 := h2 n hn hfail
  have ht : T.card < n*(n.sqrt-1) + E.card :=
    window_count S L U _ (by unfold L; positivity) (h1 n hn hfail)
  have hb : B.card ≤ (n+2)/2 := by
    by_cases hw : ∃ k : ℕ, n+2 = 2^k
    · refine le_trans (card_le_card ?_) (boundary n (by omega) hw)
      exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
    · simp [B,hw]
  refine lt_of_le_of_lt (card_le_card (t := T ∪ B) ?_) ?_
  · intro q hq
    obtain ⟨hmem,u,v,hu,hv,le,lt,rfl⟩ := mem_filter.mp hq
    obtain ⟨hw,hi⟩ := OMA.R_oeis_a110700_R1.small_mask_witness
      (n := n) (t := 3) (by decide) hmem
    obtain ⟨hc,good⟩ := in_window n u v (by omega) hu hv le lt
      (word_lower hw (by omega)) hi
    by_cases h : (∃ k : ℕ, n+2 = 2^k) → u*v ∉ C₂
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hmem,hc,h⟩,good⟩)
    · push Not at h
      exact mem_union_right _ (mem_filter.mpr ⟨h.2,hc,h.1⟩)
  · have hs : 1 ≤ n.sqrt := Nat.sqrt_pos.mpr (by omega)
    rw [Nat.mul_sub, mul_one] at ht
    have := Nat.mul_le_mul_left n hs
    have := card_union_le T B
    omega

theorem main : H1 → H2 → OMA.R_oeis_a110700_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : 62 ≤ n
  · exact large_case h1 h2 n h
  intro C₂ C₃ hfail
  by_cases he : n = 30
  · subst n
    have hs : 5 ≤ Nat.sqrt 30 := Nat.le_sqrt.mpr (by decide)
    exact exceptional30.trans_lt ((by decide : 45 < 30*5).trans_le (Nat.mul_le_mul_left 30 hs))
  obtain ⟨q,hq,hp⟩ := small_witness n hn (by omega) he
  exact False.elim (hfail q hq hp)

end OMA.R_oeis_a110700_R1_H2_R1

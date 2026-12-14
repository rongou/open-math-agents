import OMAStatements.S_oeis_a333457

/-! # Prescribing the Moran divisors of an integer

A Moran divisor is a prime times its decimal digit sum. Bounding its prime
quotient bounds the size of its digit sum regardless of how large the
ambient integer is. This lets whole sets of prime factors be adjoined at
once, and their exponents can then grow without changing the count.
-/
namespace OMA.R_oeis_a333457_R1

open OMA.S_oeis_a333457 Finset

/-- A uniform cutoff on possible digit sums when all prime quotients are at most P. -/
theorem cofactor_lt {T L P p s : ℕ} (cut : 9*L < T) (size : P*(T+8) < 10^L)
    (hp : p ≤ P) (fixed : (Nat.digits 10 (p*s)).sum=s) : s < T := by
  by_contra! large
  let j := (s-T)/9
  have splitBound : s ≤ T+8+9*j := by dsimp [j]; omega
  have grows (k : ℕ) : T+8+9*k ≤ (T+8)*10^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; nlinarith [Nat.one_le_pow k 10 (by decide)]
  have lim : p*s < 10^(L+j) := calc
    _ ≤ P*((T+8)*10^j) := Nat.mul_le_mul hp (splitBound.trans (grows j))
    _ < _ := by rw [← Nat.mul_assoc,pow_add]; exact Nat.mul_lt_mul_of_pos_right size (by positivity)
  have len := (Nat.digits_length_le_iff (b:=10) (by decide) (p*s)).mpr lim
  have sum := (Nat.digits 10 (p*s)).sum_le_card_nsmul 9 fun d hd =>
    Nat.le_of_lt_succ (Nat.digits_lt_base (by decide) hd)
  rw [fixed,smul_eq_mul] at sum
  dsimp [j] at len
  omega

/-- For every positive exponent the Moran divisors are exactly the indicated products. -/
theorem divisors_exact {l T L P e : ℕ} (S : Finset ℕ)
    (lp : l.Prime) (lP : l ≤ P) (e0 : 0 < e)
    (cut : 9*L < T) (size : P*(T+8) < 10^L)
    (l1 : (Nat.digits 10 l).sum ≠ 1) (lsq : (Nat.digits 10 (l*l)).sum ≠ l)
    (good : ∀ p ∈ S, p.Prime ∧ T ≤ p ∧ p ≤ P ∧
      (Nat.digits 10 p).sum ≠ 1 ∧ (Nat.digits 10 (l*p)).sum=l) :
    ((l*(∏ p ∈ S, p)^e).divisors.filter IsMoran) = S.image (l*·) := by
  let M := ∏ p ∈ S, p
  have mp : 0 < M := prod_pos fun p h => (good p h).1.pos
  have K : 0 < l*M^e := Nat.mul_pos lp.pos (pow_pos mp _)
  ext d
  change d ∈ (l*M^e).divisors.filter IsMoran ↔ _
  rw [mem_filter,Nat.mem_divisors,mem_image]
  constructor
  · rintro ⟨⟨div,_⟩,dpos,sd,prime⟩
    let s := (Nat.digits 10 d).sum
    let q := d/s
    have fac : q*s=d := Nat.div_mul_cancel sd
    have sp : 0 < s := Nat.pos_of_mul_pos_left (fac ▸ dpos)
    have qp : q.Prime := prime
    have qdiv := dvd_trans (show q ∣ d from ⟨s,fac.symm⟩) div
    have either : q=l ∨ q ∈ S := by
      rcases qp.dvd_mul.mp qdiv with h|h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq qp lp).mp h)
      · have hM : q ∣ M := qp.dvd_of_dvd_pow h
        obtain ⟨p,hp,dv⟩ := (qp.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hM
        exact Or.inr (((Nat.prime_dvd_prime_iff_eq qp (good p hp).1).mp dv) ▸ hp)
    have cap : q ≤ P := either.elim (fun h => h ▸ lP) (fun h => (good q h).2.2.1)
    have slt : s < T := cofactor_lt cut size cap (by rw [fac])
    have cop : s.Coprime M := Nat.Coprime.prod_right fun p hp =>
      ((good p hp).1.coprime_iff_not_dvd.mpr (fun h => by
        have := Nat.le_of_dvd sp h; have := (good p hp).2.1; omega)).symm
    have sl : s ∣ l := (cop.pow_right e).dvd_of_dvd_mul_right (dvd_trans sd div)
    rcases (Nat.dvd_prime lp).mp sl with one|same
    · have bad : (Nat.digits 10 q).sum=1 := by
        have dq : d=q := by simpa [one] using fac.symm
        simpa only [← dq] using one
      exact (either.elim (fun h => l1 (h ▸ bad)) (fun h => (good q h).2.2.2.1 bad)).elim
    · have prod : l*q=d := by simpa [same,Nat.mul_comm] using fac
      rcases either with rfl|mem
      · exact (lsq (by rw [prod]; exact same)).elim
      · exact ⟨q,mem,prod⟩
  · rintro ⟨p,hp,rfl⟩
    have pd : p ∣ M^e := dvd_trans (dvd_prod_of_mem (fun p : ℕ => p) hp) (dvd_pow_self M e0.ne')
    have ds := (good p hp).2.2.2.2
    refine ⟨⟨Nat.mul_dvd_mul_left l pd,K.ne'⟩,Nat.mul_pos lp.pos (good p hp).1.pos,?_,?_⟩
    · rw [ds]; exact dvd_mul_right _ _
    · rw [ds,Nat.mul_div_cancel_left _ lp.pos]; exact (good p hp).1

theorem count_exact {l T L P e : ℕ} (S : Finset ℕ)
    (lp : l.Prime) (lP : l ≤ P) (e0 : 0 < e)
    (cut : 9*L < T) (size : P*(T+8) < 10^L)
    (l1 : (Nat.digits 10 l).sum ≠ 1) (lsq : (Nat.digits 10 (l*l)).sum ≠ l)
    (good : ∀ p ∈ S, p.Prime ∧ T ≤ p ∧ p ≤ P ∧
      (Nat.digits 10 p).sum ≠ 1 ∧ (Nat.digits 10 (l*p)).sum=l) :
    moranDivCount (l*(∏ p ∈ S, p)^e)=S.card := by
  rw [moranDivCount,divisors_exact S lp lP e0 cut size l1 lsq good]
  exact card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left lp.pos h)


private lemma floor_sum (v H : ℕ) (h : Nat.log 10 v < H) :
    9*(∑ i ∈ range H, v/10^(i+1))+(Nat.digits 10 v).sum=v := by
  have tail : ∑ i ∈ range ((Nat.log 10 v)+1), v/10^(i+1) =
      ∑ i ∈ range H, v/10^(i+1) := by
    apply sum_subset (range_mono (by omega))
    intro i _ hi
    simp only [mem_range,not_lt] at hi
    exact Nat.div_eq_of_lt (Nat.lt_pow_of_log_lt (by decide) (by omega))
  have id := Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits (p:=10) v
  rw [tail] at id
  have := Nat.digit_sum_le 10 v
  omega

/-- Equality of digit sums under scalar multiplication means there were no
carries, including across the prescribed decimal cut. -/
theorem no_carry (t v j : ℕ)
    (eq : (Nat.digits 10 (t*v)).sum=t*(Nat.digits 10 v).sum) :
    (t*v)/10^j=t*(v/10^j) := by
  cases j with
  | zero => simp
  | succ j =>
    let H := max (Nat.log 10 v) (max (Nat.log 10 (t*v)) j)+1
    have a := floor_sum v H (by dsimp [H]; omega)
    have b := floor_sum (t*v) H (by dsimp [H]; omega)
    have le (i : ℕ) : t*(v/10^(i+1)) ≤ t*v/10^(i+1) := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    have sums : ∑ i ∈ range H, t*(v/10^(i+1)) = ∑ i ∈ range H, t*v/10^(i+1) := by
      rw [← Finset.mul_sum]; rw [eq] at b; nlinarith [congrArg (t*·) a]
    exact ((sum_eq_sum_iff_of_le (fun i _ => le i)).mp sums j
      (mem_range.mpr (by dsimp [H]; omega))).symm

/-- Among all divisors s of 10^r, only 10^r can be the digit sum of s*p
when p is prime to ten and its digit sum is 10^r. -/
theorem unique_cofactor {s r p : ℕ} (hp : p.Prime) (pbig : 5 < p)
    (ds : (Nat.digits 10 p).sum=10^r) (dvd : s ∣ 10^r)
    (fixed : (Nat.digits 10 (s*p)).sum=s) : s=10^r := by
  obtain ⟨t,ht⟩ := dvd
  have transport : t*(s*p)=10^r*p := by rw [ht]; ring
  have same : (Nat.digits 10 (t*(s*p))).sum = t*(Nat.digits 10 (s*p)).sum := by
    rw [transport,Nat.digits_base_pow_mul (by decide) hp.pos,List.sum_append,fixed]
    simpa [ds,ht] using Nat.mul_comm s t
  have no := no_carry t (s*p) r same
  rw [transport,Nat.mul_div_cancel_left _ (by positivity)] at no
  have td : t ∣ p := ⟨_,no⟩
  rcases (Nat.dvd_prime hp).mp td with one|ep
  · simpa [one] using ht.symm
  · have pr : p ∣ 10^r := ⟨s,by rw [ht,ep,Nat.mul_comm]⟩
    have := hp.dvd_of_dvd_pow pr
    have divs : (10:ℕ).divisors = {1,2,5,10} := by decide
    have mem := Nat.mem_divisors.mpr ⟨this,by decide⟩
    rw [divs] at mem; simp only [mem_insert,mem_singleton] at mem
    rcases mem with a|a|a|rfl <;> first | omega | norm_num at hp

/-- A thin consequence of Theorem 1.1 of Drmota, Mauduit and Rivat,
"Primes with an average sum of digits", Compositio Math. 145 (2009).
At x=10^b take b nearest to 2*10^r/9. The prescribed digit sum 10^r
is coprime to 9 and within a bounded distance of the central value. -/
def H1 : Prop := ∀ n : ℕ, ∃ r b : ℕ,
  n ≤ ((Icc (100*(b+1)) (10^b)).filter fun p => p.Prime ∧ (Nat.digits 10 p).sum=10^r).card

/-- The exact set of Moran divisors in the construction for the unbounded problem. -/
theorem decimal_family (r b e : ℕ) (he : 0 < e) (S : Finset ℕ)
    (sel : ∀ p ∈ S, p.Prime ∧ 100*(b+1) ≤ p ∧ p ≤ 10^b ∧ (Nat.digits 10 p).sum=10^r) :
    ((10^r*(∏ p ∈ S, p)^e).divisors.filter IsMoran) = S.image (10^r*·) := by
  let M := ∏ p ∈ S, p
  have mp : 0 < M := prod_pos fun p h => (sel p h).1.pos
  have K : 0 < 10^r*M^e := by positivity
  ext d
  change d ∈ (10^r*M^e).divisors.filter IsMoran ↔ _
  rw [mem_filter,Nat.mem_divisors,mem_image]
  constructor
  · rintro ⟨⟨div,_⟩,dpos,sd,prime⟩
    let s := (Nat.digits 10 d).sum
    let q := d/s
    have fac : q*s=d := Nat.div_mul_cancel sd
    have sp : 0 < s := Nat.pos_of_mul_pos_left (fac ▸ dpos)
    have qp : q.Prime := prime
    have qdiv := dvd_trans (show q ∣ d from ⟨s,fac.symm⟩) div
    have either : q ∣ 10 ∨ q ∈ S := by
      rcases qp.dvd_mul.mp qdiv with h|h
      · exact Or.inl (qp.dvd_of_dvd_pow h)
      · obtain ⟨p,hp,dv⟩ := (qp.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp (qp.dvd_of_dvd_pow h : q ∣ M)
        exact Or.inr (((Nat.prime_dvd_prime_iff_eq qp (sel p hp).1).mp dv) ▸ hp)
    have size : 10^(b+1)*(100*(b+1)+8)<10^(2*b+4) := by
      have grow (i : ℕ) : 100*(i+1)+8 < 10^(i+3) := by
        induction i with
        | zero => decide
        | succ i ih => rw [show i+1+3=(i+3)+1 by omega,pow_succ]; omega
      rw [show 2*b+4=(b+1)+(b+3) by omega,pow_add (10:ℕ) (b+1) (b+3)]
      exact Nat.mul_lt_mul_of_pos_left (grow b) (by positivity)
    have cap : q ≤ 10^(b+1) := by
      rcases either with h|h
      · exact (Nat.le_of_dvd (by decide) h).trans (by rw [pow_succ]; nlinarith [Nat.one_le_pow b 10 (by decide)])
      · exact (sel q h).2.2.1.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have slt : s < 100*(b+1) := cofactor_lt (L:=2*b+4) (by omega) size cap (by rw [fac])
    have cop : s.Coprime M := Nat.Coprime.prod_right fun p hp =>
      ((sel p hp).1.coprime_iff_not_dvd.mpr (fun h => by
        have := Nat.le_of_dvd sp h; have := (sel p hp).2.1; omega)).symm
    have sd10 : s ∣ 10^r := (cop.pow_right e).dvd_of_dvd_mul_right (dvd_trans sd div)
    rcases either with ten|mem
    · have n3 : ¬ 3 ∣ s := fun h =>
        (by decide : ¬ 3 ∣ 10) (Nat.prime_three.dvd_of_dvd_pow (dvd_trans h sd10))
      have hd3 := Nat.modEq_three_digits_sum d
      change d%3=s%3 at hd3
      rw [← fac,Nat.mul_mod] at hd3
      have eqs : q=2 ∨ q=5 := by
        rcases qp.dvd_mul.mp (show q ∣ 2*5 from ten) with h|h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp h)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq qp (by decide : Nat.Prime 5)).mp h)
      rcases eqs with a|a <;> rw [a] at hd3 <;> norm_num at hd3 <;> omega
    · have bq := (sel q mem).2.1
      have ss := unique_cofactor qp (by omega) (sel q mem).2.2.2 sd10 (by rw [Nat.mul_comm,fac])
      exact ⟨q,mem,by simpa [ss,Nat.mul_comm] using fac⟩
  · rintro ⟨p,hp,rfl⟩
    have pd : p ∣ M^e := dvd_trans (dvd_prod_of_mem (fun p : ℕ => p) hp) (dvd_pow_self M he.ne')
    have ds : (Nat.digits 10 (10^r*p)).sum=10^r := by
      rw [Nat.digits_base_pow_mul (by decide) (sel p hp).1.pos,List.sum_append]
      simpa using (sel p hp).2.2.2
    refine ⟨⟨Nat.mul_dvd_mul_left _ pd,K.ne'⟩,by positivity [ (sel p hp).1.pos ],?_,?_⟩
    · rw [ds]; exact dvd_mul_right _ _
    · rw [ds,Nat.mul_div_cancel_left _ (by positivity)]; exact (sel p hp).1

/-- Arbitrarily large witnesses may be chosen relatively prime to three. -/
theorem unbounded_witnesses (supply : H1) {n : ℕ} (hn : 1 ≤ n) (B : ℕ) :
    ∃ k : ℕ, B < k ∧ Nat.Coprime 3 k ∧ moranDivCount k = n := by
  obtain ⟨r,b,size⟩ := supply n
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq size
  have sel (p) (hp : p ∈ S) := mem_filter.mp (sub hp)
  have good (p) (hp : p ∈ S) : p.Prime ∧ 100*(b+1) ≤ p ∧ p ≤ 10^b ∧ (Nat.digits 10 p).sum=10^r :=
    ⟨(sel p hp).2.1,(mem_Icc.mp (sel p hp).1).1,(mem_Icc.mp (sel p hp).1).2,(sel p hp).2.2⟩
  let M := ∏ p ∈ S,p
  have big : 1 < M := by
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < S.card by omega)
    exact (good p hp).1.one_lt.trans_le (Nat.le_of_dvd (prod_pos fun q hq => (good q hq).1.pos)
      (dvd_prod_of_mem (fun q : ℕ => q) hp))
  have cop : Nat.Coprime 3 M := Nat.Coprime.prod_right fun p hp =>
    Nat.prime_three.coprime_iff_not_dvd.mpr fun bad => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (good p hp).1).mp bad
      have := (good p hp).2.1; omega
  refine ⟨10^r*M^(B+1),?_,?_,?_⟩
  · have pow := Nat.lt_pow_self (n:=B+1) big
    have le := Nat.le_mul_of_pos_left (M^(B+1)) (by positivity : 0 < 10^r)
    omega
  · exact ((by decide : Nat.Coprime 3 10).pow_right r).mul_right (cop.pow_right _)
  · rw [moranDivCount,decimal_family r b (B+1) (by omega) S good,
      card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left (by positivity) h),card]

/-- The least witness is generated by its own Moran divisors. -/
theorem lcm_preserves {k : ℕ} (hk : 0 < k) :
    let D := k.divisors.filter IsMoran
    let c := D.lcm id
    0 < c ∧ c ∣ k ∧ c.divisors.filter IsMoran = D := by
  let D := k.divisors.filter IsMoran
  let c := D.lcm id
  have dv : c ∣ k := lcm_dvd fun d hd => (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
  have cp : 0 < c := Nat.pos_of_dvd_of_pos dv hk
  refine ⟨cp,dv,?_⟩
  ext d
  constructor
  · intro hd
    have h := mem_filter.mp hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp h.1).1 dv,hk.ne'⟩,h.2⟩
  · intro hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_lcm (f:=id) hd,cp.ne'⟩,(mem_filter.mp hd).2⟩

/-- Only numbers generated by their Moran divisors need a descent witness
when the putative minimum is missing one of the factors 2 or 3. -/
def H2 : Prop := ∀ k : ℕ, 0 < k → 0 < moranDivCount k → ¬ 6 ∣ k →
    (k.divisors.filter IsMoran).lcm id = k →
    ∃ j : ℕ, 0 < j ∧ j < k ∧ moranDivCount j = moranDivCount k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a333457.main := by
  intro h1 h2
  constructor
  · intro n hn
    obtain ⟨k,pos,_,eq⟩ := unbounded_witnesses h1 hn 0
    exact ⟨k,pos,eq⟩
  · intro n hn k pos eq least
    by_contra bad
    obtain ⟨cp,dv,cs⟩ := lcm_preserves pos
    have same := congrArg Finset.card cs
    change moranDivCount _ = moranDivCount k at same
    have fix : (k.divisors.filter IsMoran).lcm id = k := by
      apply le_antisymm (Nat.le_of_dvd pos dv)
      exact le_of_not_gt fun lt => least _ cp lt (same.trans eq)
    obtain ⟨j,jp,lt,jc⟩ := h2 k pos (by omega) bad fix
    exact least j jp lt (jc.trans eq)

private theorem count_range (B k : ℕ) : ((Finset.range B).filter (fun d => d ∣ k ∧ IsMoran d)).card =
    (List.range B).countP (fun d => decide (d ∣ k ∧ IsMoran d)) := by
  have eq : (List.range B).toFinset = Finset.range B := by ext; simp
  rw [← eq]
  exact (List.nodup_range (n:=B)).card_eq_countP (P:=fun d => d ∣ k ∧ IsMoran d)

/-- If the prime factors do not exceed 37, the cofactor estimate bounds
every Moran divisor by 37*36 even for very large k. -/
theorem small_scan (k : ℕ) (kp : 0 < k) (bound : k ∣ ((37:ℕ).factorial)^5) :
    moranDivCount k =
      ((List.range 1333).countP fun d => decide (d ∣ k ∧ IsMoran d)) := by
  have same : k.divisors.filter IsMoran = (range 1333).filter (fun d => d ∣ k ∧ IsMoran d) := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,mem_range]
    constructor
    · rintro ⟨⟨div,_⟩,moran⟩
      obtain ⟨dpos,ds,prime⟩ := moran
      let s := (Nat.digits 10 d).sum
      let q := d/s
      have qp : q.Prime := prime
      have fac : q*s=d := Nat.div_mul_cancel ds
      have qf := qp.dvd_of_dvd_pow (dvd_trans (show q ∣ d from ⟨s,fac.symm⟩) (dvd_trans div bound))
      have cap : q ≤ 37 := qp.dvd_factorial.mp qf
      have slt : s < 37 := cofactor_lt (L:=4) (by decide) (by decide) cap (by rw [fac])
      exact ⟨by nlinarith [Nat.mul_le_mul cap (show s ≤ 36 by omega)],div,dpos,ds,prime⟩
    · rintro ⟨_,dv,hm⟩; exact ⟨⟨dv,kp.ne'⟩,hm⟩
  rw [moranDivCount,same]
  exact count_range _ _

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem concrete_counts : moranDivCount 759999240 = 35 ∧ moranDivCount 1519998480 = 36 := by
  constructor
  · rw [small_scan _ (by decide) (by decide)]; decide +kernel
  · rw [small_scan _ (by decide) (by decide)]; decide +kernel

end OMA.R_oeis_a333457_R1

import OMAReductions.R_oeis_a175424_R1

/-!
A decimal digit test on individual powers suffices for the iteration bound.
A nonunits zero immediately ends the iteration. Four fives in those positions
make the next exponent divisible by 625. Combined with the units digit and,
where necessary, an even digit, this forces an actual zero in the next power.
Sixteen fives suffice for every even units digit by a four-residue cycle.

The finite certificate covers every positive 7-smooth exponent through a
quadrillion for bases two and six. Repeated squaring verifies the decimal
suffixes without constructing the full powers. The bounded exceptional
trajectories include the fixed point 25 and the cycle 36, 216.
-/

namespace OMA.R_oeis_a175424_R1_H2_R3
open OMA.S_oeis_a175424
private theorem step_eq (n : ℕ) (hn : n ≠ 0) : step n = (n % 10) ^ (Nat.digits 10 (n / 10)).prod := by
  rw [step,Nat.digits_def' (by decide : 1<10) (Nat.pos_of_ne_zero hn)]
  generalize Nat.digits 10 (n / 10) = ds
  generalize n % 10 = b
  induction ds generalizing b with
  | nil => simp
  | cons a ds ih => simp [ih,pow_mul]
private theorem value_le_of_hit {n k : ℕ} (hit : step^[k] n < 10) (hk : k ≤ 4) : a n ≤ 4 := by
  classical
  have h : ∃ t, step^[t] n < 10 := ⟨k,hit⟩
  rw [a,dif_pos h]
  exact_mod_cast (Nat.find_min' h hit).trans hk
private theorem five_suffix (q k : ℕ) (hq : q=125 ∨ q=625) :
    (5^(2*k) * q) % 1000 = q := by
  induction k with
  | zero => rcases hq with rfl|rfl <;> decide
  | succ k ih =>
    rw [show 2*(k+1)=2+2*k by omega,pow_add,Nat.mul_assoc,Nat.mul_mod,ih]
    rcases hq with rfl|rfl <;> decide

private theorem five_suffix4 (k : ℕ) : 5^(4*k+8) % 10000 = 625 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 4*(k+1)+8=4+(4*k+8) by omega,pow_add,Nat.mul_mod,ih]
    decide

private theorem five_digit_prod_even {n : ℕ} (hn : n%1000=125 ∨ n%1000=625) :
    n%10=5 ∧ Even (Nat.digits 10 (n/10)).prod := by
  have hb : n/10 ≠ 0 := by omega
  rw [Nat.digits_def' (by decide : 1<10) (Nat.pos_of_ne_zero hb),List.prod_cons]
  have h2 : n/10%10=2 := by omega
  rw [h2]
  exact ⟨by omega,even_two_mul _⟩

private theorem five_digit_prod_twelve {n : ℕ} (hn : n%1000=625) :
    n%10=5 ∧ 12 ∣ (Nat.digits 10 (n/10)).prod := by
  have hb : 0<n/10 := by omega
  have hc : 0<n/10/10 := by omega
  rw [Nat.digits_def' (by decide : 1<10) hb,List.prod_cons,
      Nat.digits_def' (by decide : 1<10) hc,List.prod_cons]
  rw [show n/10%10=2 by omega,show n/10/10%10=6 by omega]
  exact ⟨by omega,⟨_,by ring⟩⟩

private theorem five_zero_digit {n : ℕ} (hn : n%10000=625) (hbig : 1000≤n) : step n=1 := by
  rw [step_eq n (by omega)]
  rw [Nat.digits_def' (b:=10) (by decide) (show 0<n/10 by omega),List.prod_cons,
      Nat.digits_def' (b:=10) (by decide) (show 0<n/10/10 by omega),List.prod_cons,
      Nat.digits_def' (b:=10) (by decide) (show 0<n/10/10/10 by omega),List.prod_cons]
  simp [show n/10/10/10%10=0 by omega]

private theorem five_fixed : step 25 = 25 := by decide +kernel

private theorem five_multiple_twelve (u : ℕ) (hu : 12 ∣ u) : step (5^u) = 1 := by
  rcases hu with ⟨k,rfl⟩
  cases k with
  | zero => decide +kernel
  | succ k =>
    apply five_zero_digit
    · simpa only [show 4*(3*k+1)+8 = 12*(k+1) by omega] using five_suffix4 (3*k+1)
    · exact (by decide : 1000 ≤ 5^8).trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem five_even (u : ℕ) (he : Even u) :
    step^[2] (5^u) = 1 ∨ step^[2] (5^u) = 25 := by
  obtain ⟨k,hk⟩ := he
  by_cases ht : k<2
  · interval_cases k <;> subst u <;> decide +kernel
  have heq : 5^u % 1000 = 625 := by
    rw [show u = 2*(k-2)+4 by omega,pow_add]
    exact five_suffix 625 _ (Or.inr rfl)
  obtain ⟨h5,hd⟩ := five_digit_prod_twelve heq
  left
  change step (step (5^u)) = 1
  rw [step_eq (5^u) (by positivity),h5]
  exact five_multiple_twelve _ hd

private theorem five_four (n : ℕ) (hn : n%10=5) :
    step^[4] n < 10 ∨ step^[4] n=25 := by
  let e := (Nat.digits 10 (n/10)).prod
  have hfirst : step n=5^e := by rw [step_eq n (by omega),hn]
  change step (step (step (step n))) < 10 ∨ step (step (step (step n))) = 25
  rw [hfirst]
  by_cases hlow : e<3
  · interval_cases e <;> decide +kernel
  by_cases he : Even e
  · rcases five_even e he with h|h
    · change step (step (5^e))=1 at h
      rw [h]
      decide +kernel
    · change step (step (5^e))=25 at h
      rw [h,five_fixed]
      exact Or.inr rfl
  · have hu : e%2=1 := by rw [Nat.even_iff] at he; omega
    have hpow : 5^e%1000=125 := by
      rw [show e=2*((e-3)/2)+3 by omega,pow_add]
      exact five_suffix 125 _ (Or.inl rfl)
    obtain ⟨h5,hd⟩ := five_digit_prod_even (Or.inl hpow)
    have hnext := five_even _ hd
    rw [step_eq (5^e) (by positivity),h5]
    rcases hnext with h|h
    · left
      change step (step _) = 1 at h
      omega
    · exact Or.inr h

private theorem five_case {n : ℕ} (hn : n%10=5) : a n ≤ 4 := by
  rcases five_four n hn with small|fixed
  · exact value_le_of_hit small (by decide)
  by_cases h : ∃ k, step^[k] n<10
  · obtain ⟨k,hk⟩ := h
    by_cases hk4 : k≤4
    · exact value_le_of_hit hk hk4
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show 4≤k by omega)
    rw [hd,Nat.add_comm,Function.iterate_add_apply,fixed] at hk
    have hiter : step^[d] 25 = 25 := Function.IsFixedPt.iterate five_fixed d
    omega
  · simp [a,h]
private theorem odd_pow_class {b : ℕ} (hb : b ∈ ({1,3,7,9}:Finset ℕ)) (e : ℕ) :
    b^e % 20 ∈ ({1,3,7,9}:Finset ℕ) := by
  induction e with
  | zero => decide +revert
  | succ e ih =>
    rw [pow_succ,Nat.mul_mod]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hb ih ⊢
    rcases hb with rfl|rfl|rfl|rfl <;> rcases ih with h|h|h|h <;> rw [h] <;> decide

private theorem odd_quot_even {x : ℕ} (hx : 10≤x) (hc : x%20 ∈ ({1,3,7,9}:Finset ℕ)) :
    Even (Nat.digits 10 (x/10)).prod := by
  rw [Nat.digits_def' (by decide : 1<10) (show 0<x/10 by omega),List.prod_cons]
  have evenTens : Even (x/10%10) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    rw [Nat.even_iff]
    omega
  exact evenTens.mul_right _

private theorem odd_step_class {x : ℕ} (hx : 10≤x) (hc : x%20 ∈ ({1,3,7,9}:Finset ℕ)) :
    step x % 20 ∈ ({1,9}:Finset ℕ) := by
  obtain ⟨k,hk⟩ := odd_quot_even hx hc
  have hb : x%10 ∈ ({1,3,7,9}:Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc ⊢
    omega
  obtain h := odd_pow_class hb k
  rw [step_eq x (by omega),hk,pow_add,Nat.mul_mod]
  simp only [Finset.mem_insert,Finset.mem_singleton] at h ⊢
  rcases h with h|h|h|h <;> rw [h] <;> decide

private theorem odd_last_class {x : ℕ} (hx : 10≤x) (hc : x%20 ∈ ({1,9}:Finset ℕ)) :
    step x % 20 = 1 := by
  have hc' : x%20=1 ∨ x%20=9 := by simpa using hc
  have hb : x%20 ∈ ({1,3,7,9}:Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  obtain ⟨k,hk⟩ := odd_quot_even hx hb
  rw [step_eq x (by omega),hk,← two_mul,pow_mul,Nat.pow_mod]
  have hv : x%10=1 ∨ x%10=9 := by omega
  rcases hv with h|h <;> rw [h] <;> norm_num

private theorem odd_single (x : ℕ) (hx : x<10) : step x=x := by
  interval_cases x <;> decide +kernel

private theorem odd_base_case {n : ℕ} (hn : n%10=3 ∨ n%10=7 ∨ n%10=9) : a n≤4 := by
  apply value_le_of_hit (k:=4) _ (by decide)
  let x := step n
  let y := step x
  let z := step y
  change step z<10
  have hxclass : x%20 ∈ ({1,3,7,9}:Finset ℕ) := by
    dsimp only [x]
    rw [step_eq n (by omega)]
    apply odd_pow_class
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  by_cases hx : x<10
  · simpa only [z,y,odd_single x hx] using hx
  have hyclass : y%20 ∈ ({1,9}:Finset ℕ) := odd_step_class (by omega) hxclass
  by_cases hy : y<10
  · simpa only [z,odd_single y hy] using hy
  have hzclass : z%20=1 := odd_last_class (by omega) hyclass
  have hlast : z%10=1 := by omega
  rw [step_eq z (by omega),hlast,one_pow]
  decide
private theorem multiple_zero {b e : ℕ} (hb : b=2 ∨ b=6) (he : 0<e)
    (hd : 1250 ∣ e) : step (b^e)=1 := by
  have hbase : b^1250%100000=90624 ∨ b^1250%100000=9376 := by
    rcases hb with rfl|rfl <;> decide +kernel
  have hcycle (k : ℕ) :
      b^(1250*(k+1))%100000=90624 ∨ b^(1250*(k+1))%100000=9376 := by
    induction k with
    | zero => simpa only [Nat.zero_add,mul_one] using hbase
    | succ k ih =>
      rw [show 1250*(k+1+1) = 1250*(k+1)+1250 by omega,pow_add,Nat.mul_mod]
      rcases ih with h|h <;> rcases hbase with h'|h' <;> rw [h,h'] <;> decide
  have hr : b^e%100000=90624 ∨ b^e%100000=9376 := by
    obtain ⟨k,hk⟩ := hd
    cases k with
    | zero => omega
    | succ k => simpa only [hk] using hcycle k
  have hge : 10000≤b^e := by
    have he' : 14≤e := by obtain ⟨k,hk⟩ := hd; omega
    calc
      10000 ≤ 2^14 := by decide
      _ ≤ b^14 := Nat.pow_le_pow_left (by omega) _
      _ ≤ b^e := Nat.pow_le_pow_right (by omega) he'
  let n := b^e
  change 10000≤n at hge
  change n%100000=90624 ∨ n%100000=9376 at hr
  change step n=1
  rw [step_eq n (by omega),Nat.digits_def' (b:=10) (by decide) (show 0<n/10 by omega),List.prod_cons,
      Nat.digits_def' (b:=10) (by decide) (show 0<n/10/10 by omega),List.prod_cons,
      Nat.digits_def' (b:=10) (by decide) (show 0<n/10/10/10 by omega),List.prod_cons]
  rcases hr with hr|hr
  · simp [show n/10/10/10%10=0 by omega]
  · rw [Nat.digits_def' (b:=10) (by decide) (show 0<n/10/10/10/10 by omega),List.prod_cons]
    simp [show n/10/10/10/10%10=0 by omega]
private theorem six625_zero {e : ℕ} (he : 0<e) (hd : 625 ∣ e) : step (6^e)=1 := by
  have hcycle (k : ℕ) : 6^(625*(k+1))%100000=9376 := by
    induction k with
    | zero => decide +kernel
    | succ k ih =>
      rw [show 625*(k+1+1)=625*(k+1)+625 by omega,pow_add,Nat.mul_mod,ih]
      decide +kernel
  obtain ⟨k,rfl⟩ := hd
  cases k with
  | zero => omega
  | succ k =>
    let n := 6^(625*(k+1))
    have hg : 10000≤n := (by decide : 10000≤6^6).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    have hr : n%100000=9376 := hcycle k
    change step n=1
    rw [step_eq n (by omega),Nat.digits_def' (b:=10) (by decide) (show 0<n/10 by omega),List.prod_cons,
      Nat.digits_def' (b:=10) (by decide) (show 0<n/10/10 by omega),List.prod_cons,
      Nat.digits_def' (b:=10) (by decide) (show 0<n/10/10/10 by omega),List.prod_cons,
      Nat.digits_def' (b:=10) (by decide) (show 0<n/10/10/10/10 by omega),List.prod_cons]
    simp [show n/10/10/10/10%10=0 by omega]

private theorem five_count_prod (ds : List ℕ) : 5^(ds.count 5) ∣ ds.prod := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    by_cases he : d=5
    · subst d
      rw [List.count_cons_self,pow_succ',List.prod_cons]
      exact Nat.mul_dvd_mul_left 5 ih
    · rw [List.count_cons_of_ne he,List.prod_cons]
      exact dvd_mul_of_dvd_right ih d

private theorem two_last_class {e : ℕ} (he : 0<e) :
    2^e%10=6 ∨ 2^e%10=4 ∨ (¬ Even e ∧ (2^e%10=2 ∨ 2^e%10=8)) := by
  have periodic (k : ℕ) (r : Fin 4) : 2^(4*k+(r.val+1))%10=2^(r.val+1)%10 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 4*(k+1)+(r.val+1)=4+(4*k+(r.val+1)) by omega,pow_add,Nat.mul_mod,ih]
      fin_cases r <;> decide
  have h := periodic ((e-1)/4) ⟨(e-1)%4,by omega⟩
  dsimp only at h
  rw [show 4*((e-1)/4)+((e-1)%4+1)=e by omega] at h
  have bound : (e-1)%4<4 := Nat.mod_lt _ (by decide)
  rw [Nat.even_iff]
  interval_cases hr : (e-1)%4 <;> norm_num at h <;> omega

private theorem digit_pattern_finishes {b e : ℕ} (hb : b=2 ∨ b=6) (he : 1≤e)
    (pattern : 0 ∈ Nat.digits 10 (b^e/10) ∨
      (4 ≤ (Nat.digits 10 (b^e/10)).count 5 ∧
      (b=6 ∨ Even e ∨ ∃ d ∈ Nat.digits 10 (b^e/10), Even d))) :
    ∃ j ≤ 3, step^[j] (b^e)<10 := by
  let ds := Nat.digits 10 (b^e/10)
  have hbn : b≠0 := by omega
  have hs : step (b^e)=(b^e%10)^ds.prod := step_eq _ (pow_ne_zero _ hbn)
  rcases pattern with zero|⟨count,branch⟩
  · have hz : (0:ℕ) ∣ ds.prod := List.dvd_prod zero
    refine ⟨1,by decide,?_⟩
    change step (b^e)<10
    have hzero : ds.prod=0 := by simpa using hz
    simp [hs,hzero]
  have hd : 625 ∣ ds.prod := (Nat.pow_dvd_pow 5 count).trans (five_count_prod ds)
  by_cases hh : ds.prod=0
  · refine ⟨1,by decide,?_⟩
    change step (b^e)<10
    simp [hs,hh]
  have hpos := Nat.pos_of_ne_zero hh
  have hfinal : step ((b^e%10)^ds.prod)=1 := by
    rcases hb with rfl|rfl
    · rcases two_last_class he with h|h|⟨hne,h⟩
      · rw [h]
        exact six625_zero hpos hd
      · rw [h,show (4:ℕ)^ds.prod=2^(2*ds.prod) by rw [pow_mul]; rfl]
        exact multiple_zero (Or.inl rfl) (by omega) (by omega)
      · have heven : 2 ∣ ds.prod := by
          rcases branch with bad|bad|⟨d,hd',hev⟩
          · omega
          · contradiction
          · exact (even_iff_two_dvd.mp hev).trans (List.dvd_prod hd')
        have hmul : 1250 ∣ ds.prod := (by decide : Nat.Coprime 2 625).mul_dvd_of_dvd_of_dvd heven hd
        rcases h with h|h
        · rw [h]
          exact multiple_zero (Or.inl rfl) hpos hmul
        · rw [h,show (8:ℕ)^ds.prod=2^(3*ds.prod) by rw [pow_mul]; rfl]
          exact multiple_zero (Or.inl rfl) (by omega) (dvd_mul_of_dvd_right hmul 3)
    · have hlast (k : ℕ) : 6^(k+1)%10=6 := by
        induction k with
        | zero => decide
        | succ k ih => rw [pow_succ,Nat.mul_mod,ih]
      rw [show 6^e%10=6 by simpa only [show e-1+1=e by omega] using hlast (e-1)]
      exact six625_zero hpos hd
  refine ⟨2,by decide,?_⟩
  change step (step (b^e))<10
  rw [hs,hfinal]
  decide
private def Settles (x k : ℕ) : Prop :=
  (∃ t : ℕ, step^[t] x < 10) → ∃ u ≤ k, step^[u] x < 10

private theorem settles_small {x k : ℕ} (hx : x < 10) : Settles x k :=
  fun _ => ⟨0, Nat.zero_le _, hx⟩

private theorem settles_succ {x k : ℕ} (h : Settles (step x) k) : Settles x (k+1) := by
  rintro ⟨t, ht⟩
  cases t with
  | zero => exact ⟨0, Nat.zero_le _, ht⟩
  | succ t =>
    obtain ⟨u, hu, hh⟩ := h ⟨t, ht⟩
    exact ⟨u+1, by omega, hh⟩

private theorem value_settles {n : ℕ} (h : Settles n 4) : a n ≤ 4 := by
  classical
  by_cases hx : ∃ k, step^[k] n < 10
  · obtain ⟨u, hu, hit⟩ := h hx
    exact value_le_of_hit hit hu
  · simp [a, hx]

private theorem cycle_settles {x k : ℕ} (hx : x = 36 ∨ x = 216) : Settles x k := by
  have a36 : step 36 = 216 := by decide +kernel
  have a216 : step 216 = 36 := by decide +kernel
  have loop (t : ℕ) : step^[t] x = 36 ∨ step^[t] x = 216 := by
    induction t with
    | zero => exact hx
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h <;> simp [h, a36, a216]
  rintro ⟨t, ht⟩
  rcases loop t with h | h <;> omega

private def modPower (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k+1, e =>
    if e = 0 then 1 % m else
      let t := modPower b m k (e/2)
      (t * t * (if e%2=0 then 1 else b)) % m

private theorem modPower_eq (b m k e : ℕ) (he : e < 2^k) :
    modPower b m k e = b^e % m := by
  induction k generalizing e with
  | zero =>
    have h : e = 0 := by simpa using he
    simp [h, modPower]
  | succ k ih =>
    by_cases h : e = 0
    · simp [h, modPower]
    have he' : e/2 < 2^k := by rw [pow_succ] at he; omega
    rw [modPower, if_neg h, ih _ he']
    by_cases even : e%2 = 0
    · simp only [if_pos even, mul_one, Nat.mul_mod_mod, Nat.mod_mul_mod]
      conv_rhs => rw [show e = e/2 + e/2 by omega, pow_add]
    · simp only [if_neg even]
      conv_rhs => rw [show e = (e/2 + e/2) + 1 by omega, pow_succ, pow_add]
      simp [Nat.mul_mod]

private def zeroDigit : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, x => x%10 == 0 || zeroDigit k (x/10)

private theorem mod_zero_digit (k x : ℕ) (hx : 10^k ≤ x)
    (hz : zeroDigit k (x % 10^k) = true) : 0 ∈ Nat.digits 10 x := by
  induction k generalizing x with
  | zero => simp [zeroDigit] at hz
  | succ k ih =>
    have x0 : x ≠ 0 := by have := (show 0 < 10^(k+1) by positivity); omega
    rw [Nat.digits_eq_cons_digits_div (by decide) x0]
    simp only [zeroDigit, Bool.or_eq_true, beq_iff_eq] at hz
    have ten : 10 ∣ 10^(k+1) := dvd_pow_self _ (by omega)
    rcases hz with h | h
    · exact List.mem_cons.mpr (Or.inl (by simpa only [Nat.mod_mod_of_dvd _ ten] using h.symm))
    · apply List.mem_cons_of_mem
      apply ih
      · apply Nat.le_div_iff_mul_le (by decide) |>.2
        simpa only [pow_succ] using hx
      · simpa only [pow_succ, Nat.mod_mul_left_div_self] using h
private def powerZero (b e : ℕ) : Bool :=
  zeroDigit 110 (modPower b (10^111) (e.log2+1) e / 10)

private theorem powerZero_sound {b e : ℕ} (hb : 2 ≤ b) (he : 400 ≤ e)
    (hc : powerZero b e = true) : step (b^e) = 1 := by
  have pbound : e < 2^(e.log2+1) := (Nat.log2_lt (by omega : e ≠ 0)).1 (by omega)
  have hpos : 0 < b := (by decide : 0 < 2).trans_le hb
  have large : 10^111 ≤ b^e := by
    calc
      10^111 ≤ 2^400 := by decide +kernel
      _ ≤ b^400 := Nat.pow_le_pow_left hb 400
      _ ≤ b^e := Nat.pow_le_pow_right hpos he
  have pos : b^e ≠ 0 := by have := pow_pos (by omega : 0 < b) e; omega
  rw [step_eq _ pos]
  apply show (Nat.digits 10 (b^e/10)).prod = 0 → _ from fun h => by simp [h]
  apply List.prod_eq_zero (by
    apply mod_zero_digit 110 (b^e/10)
    · exact (Nat.le_div_iff_mul_le (by decide)).2 large
    · simpa only [powerZero, modPower_eq _ _ _ _ pbound,
        show (10^111 : ℕ) = 10^110 * 10 by rfl, Nat.mod_mul_left_div_self] using hc)

private def certifies (k b e : ℕ) : Bool :=
  if b ≤ 1 then true else
  if 400 ≤ e then (k != 0) && powerZero b e else
  let x := b^e
  if x < 10 ∨ x = 36 ∨ x = 216 then true else
  match k with
  | 0 => false
  | j+1 => certifies j (x%10) (Nat.digits 10 (x/10)).prod

private theorem certifies_sound (k b e : ℕ) (hc : certifies k b e = true) :
    Settles (b^e) k := by
  induction k generalizing b e with
  | zero =>
    by_cases small : b ≤ 1
    · apply settles_small
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · cases e <;> simp
      · simp
    by_cases big : 400 ≤ e
    · simp [certifies, small, big] at hc
    by_cases terminal : b^e < 10 ∨ b^e = 36 ∨ b^e = 216
    · exact terminal.elim settles_small cycle_settles
    · simp [certifies, small, big, terminal] at hc
  | succ k ih =>
    by_cases small : b ≤ 1
    · apply settles_small
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · cases e <;> simp
      · simp
    by_cases big : 400 ≤ e
    · apply settles_succ
      have hh := powerZero_sound (by omega : 2 ≤ b) big (by simpa [certifies, small, big] using hc)
      apply settles_small
      simp [hh]
    by_cases terminal : b^e < 10 ∨ b^e = 36 ∨ b^e = 216
    · exact terminal.elim settles_small cycle_settles
    · apply settles_succ
      rw [step_eq _ (pow_ne_zero _ (by omega : b ≠ 0))]
      apply ih
      rw [certifies] at hc
      simpa only [if_neg small, if_neg big, if_neg terminal] using hc
private def Smooth (e : ℕ) : Prop :=
  ∃ i j k w : ℕ, e = 2^i * 3^j * 5^k * 7^w

private theorem smooth_digit {d : ℕ} (hpos : 0 < d) (hlt : d < 10) : Smooth d := by
  have small : ∃ i j k w : Fin 4, d = 2^i.val * 3^j.val * 5^k.val * 7^w.val := by
    interval_cases d <;> decide +kernel
  obtain ⟨i, j, k, w, h⟩ := small
  exact ⟨i, j, k, w, h⟩

private theorem smooth_mul {x y : ℕ} (hx : Smooth x) (hy : Smooth y) : Smooth (x*y) := by
  obtain ⟨i, j, k, w, rfl⟩ := hx
  obtain ⟨a, b, c, d, rfl⟩ := hy
  exact ⟨i+a,j+b,k+c,w+d, by simp only [pow_add]; ring⟩

private theorem smooth_digits (n : ℕ) (h : 0 < (Nat.digits 10 n).prod) :
    Smooth (Nat.digits 10 n).prod := by
  have aux (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) (hp : 0 < ds.prod) : Smooth ds.prod := by
    induction ds with
    | nil => exact ⟨0,0,0,0,by decide⟩
    | cons a ds ih =>
      simp only [List.prod_cons] at hp ⊢
      have ha : 0 < a := Nat.pos_of_mul_pos_right hp
      have hs : 0 < ds.prod := Nat.pos_of_mul_pos_left hp
      exact smooth_mul (smooth_digit ha (hd a List.mem_cons_self))
        (ih (fun d h => hd d (List.mem_cons_of_mem _ h)) hs)
  exact aux _ (fun _ h => Nat.digits_lt_base (by decide) h) h

private theorem index_lt {p v i cap : ℕ} (hp : 0 < p) (hv : 0 < v)
    (hd : p^i ∣ v) (hl : v < p^cap) : i < cap := by
  by_contra! hc
  exact (not_le_of_gt hl) ((Nat.pow_le_pow_right hp hc).trans (Nat.le_of_dvd hv hd))
private def row (i : ℕ) : Prop :=
  ∀ (j : Fin 32) (k : Fin 22) (w : Fin 18),
    let e := 2^i * 3^j.val * 5^k.val * 7^w.val
    e ≤ 10^15 → certifies 3 2 e = true ∧ certifies 3 6 e = true

private instance (i : ℕ) : Decidable (row i) := by
  unfold row
  infer_instance
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_rows (i : Fin 50) : row i := by
  fin_cases i <;> decide +kernel

private theorem finite_power {b e : ℕ} (hb : b = 2 ∨ b = 6) (hs : Smooth e)
    (small : e ≤ 10^15) : Settles (b^e) 3 := by
  obtain ⟨i,j,k,w,eq⟩ := hs
  have pos : 0 < e := by rw [eq]; positivity
  have hi : i < 50 := index_lt (by decide : 0 < 2) pos
    (show 2^i ∣ e from ⟨3^j*5^k*7^w, by rw [eq]; ring⟩) (lt_of_le_of_lt small (by decide))
  have hj : j < 32 := index_lt (by decide : 0 < 3) pos
    (show 3^j ∣ e from ⟨2^i*5^k*7^w, by rw [eq]; ring⟩) (lt_of_le_of_lt small (by decide))
  have hk : k < 22 := index_lt (by decide : 0 < 5) pos
    (show 5^k ∣ e from ⟨2^i*3^j*7^w, by rw [eq]; ring⟩) (lt_of_le_of_lt small (by decide))
  have hw : w < 18 := index_lt (by decide : 0 < 7) pos
    (show 7^w ∣ e from ⟨2^i*3^j*5^k, by rw [eq]; ring⟩) (lt_of_le_of_lt small (by decide))
  subst e
  obtain ⟨cert2,cert6⟩ := all_rows ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩ ⟨w,hw⟩ small
  rcases hb with rfl | rfl
  · exact certifies_sound _ _ _ cert2
  · exact certifies_sound _ _ _ cert6

private theorem sixteen_cycle_core (D b m r : ℕ) (S : Finset ℕ) (hbase : b^D%m=r)
    (hr : r∈S) (hclosed : ∀ v∈S, v*r%m∈S) (k : ℕ) : b^(D*(k+1))%m∈S := by
  induction k with
  | zero => simpa only [Nat.zero_add,mul_one,hbase] using hr
  | succ k ih =>
    rw [Nat.mul_add,mul_one,pow_add,Nat.mul_mod,hbase]
    exact hclosed _ ih

private theorem two_sixteen_zero {e : ℕ} (he : 0<e) (hd : 5^16 ∣ e) : step (2^e)=1 := by
  let S : Finset ℕ := {3263499879186432,56259918212890624,96736500120813568,43740081787109376}
  have hfirst : (2:ℕ)^(5^16)%(10^17)=3263499879186432 := by
    exact (modPower_eq 2 (10^17) 38 (5^16) (by decide +kernel)).symm.trans (by decide +kernel)
  have closed (r : ℕ) (hr : r∈S) : (r*3263499879186432)%(10^17)∈S := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> decide +kernel
  have hz (r : ℕ) (hr : r∈S) : zeroDigit 16 (r/10)=true := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> decide +kernel
  have cycle := sixteen_cycle_core (5^16) 2 (10^17) 3263499879186432 S hfirst (by decide) closed
  clear hfirst
  have pos : 100≤e := by obtain ⟨k,hk⟩ := hd; norm_num at hk; omega
  have big : 10^17 ≤ 2^e := (by decide : 10^17 ≤ 2^100).trans (Nat.pow_le_pow_right (by decide) pos)
  have remIn : 2^e%(10^17) ∈ S := by
    obtain ⟨k,hk⟩ := hd
    cases k with
    | zero => omega
    | succ k => rw [hk]; apply cycle
  have zero : 0∈Nat.digits 10 (2^e/10) := by
    apply mod_zero_digit 16
    · exact (Nat.le_div_iff_mul_le (by decide)).2 big
    · simpa only [show (10^17:ℕ)=10^16*10 by rfl,Nat.mod_mul_left_div_self] using hz _ remIn
  rw [step_eq _ (by positivity),List.prod_eq_zero zero,pow_zero]

private theorem sixteen_fives_finishes {n : ℕ}
    (hu : n%10=2 ∨ n%10=4 ∨ n%10=6 ∨ n%10=8)
    (hc : 16≤(Nat.digits 10 (n/10)).count 5) : ∃ j≤3, step^[j] n<10 := by
  let t := (Nat.digits 10 (n/10)).prod
  have hd : 5^16 ∣ t := (Nat.pow_dvd_pow 5 hc).trans (five_count_prod _)
  have hfirst : step n=(n%10)^t := step_eq n (by omega)
  by_cases h0 : t=0
  · exact ⟨1,by decide,by change step n<10; simp [hfirst,h0]⟩
  have hp : 0<t := Nat.pos_of_ne_zero h0
  have hsecond : step ((n%10)^t)=1 := by
    rcases hu with h|h|h|h <;> rw [h]
    · exact two_sixteen_zero hp hd
    · rw [show (4:ℕ)^t=2^(2*t) by rw [pow_mul]; rfl]
      exact two_sixteen_zero (by omega) (dvd_mul_of_dvd_right hd _)
    · exact six625_zero hp ((by decide : 625 ∣ 5^16).trans hd)
    · rw [show (8:ℕ)^t=2^(3*t) by rw [pow_mul]; rfl]
      exact two_sixteen_zero (by omega) (dvd_mul_of_dvd_right hd _)
  exact ⟨2,by decide,by change step (step n)<10; rw [hfirst,hsecond]; decide⟩

private theorem sixteen_fives_finish {e : ℕ} (he : 0<e)
    (h : 16≤(Nat.digits 10 (2^e/10)).count 5) :
    ∃ i≤3, step^[i] (2^e)<10 := by
  have cases := two_last_class he
  exact sixteen_fives_finishes (by tauto) h

/-- A decimal digit condition on individual powers of two. Four nonunits
fives suffice for even exponents or in the presence of an even nonunits digit.
Sixteen nonunits fives suffice in every case. -/
def H1 : Prop :=
  ∀ e : ℕ, (∃ i j k w : ℕ, e = 2^i * 3^j * 5^k * 7^w) →
    10^15 < e → ¬ 1250 ∣ e → ¬ 5^16 ∣ e →
    let ds := Nat.digits 10 (2^e / 10)
    0 ∈ ds ∨ 16 ≤ ds.count 5 ∨ (4 ≤ ds.count 5 ∧ (Even e ∨ ∃ d ∈ ds, Even d))

/-- A decimal digit condition on individual powers of six. -/
def H2 : Prop :=
  ∀ e : ℕ, (∃ i j k w : ℕ, e = 2^i * 3^j * 5^k * 7^w) →
    10^15 < e → ¬ 625 ∣ e →
    let ds := Nat.digits 10 (6^e / 10)
    0 ∈ ds ∨ 4 ≤ ds.count 5

theorem main : H1 → H2 → OMA.R_oeis_a175424_R1.H2 := by
  rintro h2 h6 _ ⟨n,rfl⟩
  have powers {b e : ℕ} (hb : b=2 ∨ b=6) (hs : Smooth e) : Settles (b^e) 3 := by
    by_cases small : e ≤ 10^15
    · exact finite_power hb hs small
    have he : 0 < e := by omega
    by_cases m : 1250 ∣ e
    · apply settles_succ
      apply settles_small
      rw [multiple_zero hb he m]
      decide
    rcases hb with rfl | rfl
    · by_cases m16 : 5^16 ∣ e
      · apply settles_succ
        apply settles_small
        rw [two_sixteen_zero he m16]
        decide
      obtain pattern := h2 e hs (by omega) m m16
      rcases pattern with zero | count | ⟨count,h⟩
      · exact fun _ => digit_pattern_finishes (b:=2) (Or.inl rfl) he (Or.inl zero)
      · exact fun _ => sixteen_fives_finish he count
      · exact fun _ => digit_pattern_finishes (b:=2) (Or.inl rfl) he (Or.inr ⟨count,Or.inr h⟩)
    · by_cases m6 : 625 ∣ e
      · apply settles_succ
        apply settles_small
        rw [six625_zero he m6]
        decide
      obtain pattern := h6 e hs (by omega) m6
      exact fun _ => digit_pattern_finishes (b:=6) (Or.inr rfl) he (by
        rcases pattern with h | cnt
        · exact Or.inl h
        · exact Or.inr ⟨cnt,Or.inl rfl⟩)
  by_cases hn : n = 0
  · subst n
    exact value_le_of_hit (k:=0) (by decide) (by decide)
  let d := n % 10
  let e := (Nat.digits 10 (n/10)).prod
  have st : step n = d^e := step_eq n hn
  have lt : d < 10 := Nat.mod_lt _ (by decide)
  by_cases ez : e = 0
  · apply value_le_of_hit (k:=1) _ (by decide)
    simpa only [Function.iterate_one, st, ez, pow_zero] using (by decide : 1 < 10)
  have hs : Smooth e := smooth_digits _ (by omega)
  by_cases odd : d=3 ∨ d=7 ∨ d=9
  · exact odd_base_case odd
  by_cases hf : d=5
  · exact five_case hf
  apply value_settles
  apply settles_succ
  rw [st]
  have cases : d=0 ∨ d=1 ∨ d=2 ∨ d=4 ∨ d=6 ∨ d=8 := by omega
  rcases cases with hd | hd | hd | hd | hd | hd
  · rw [hd, zero_pow ez]
    exact settles_small (by decide)
  · rw [hd, one_pow]
    exact settles_small (by decide)
  · rw [hd]
    exact powers (Or.inl rfl) hs
  · rw [hd, show (4:ℕ) = 2^2 by decide, ← pow_mul]
    exact powers (Or.inl rfl) (smooth_mul (smooth_digit (by decide) (by decide)) hs)
  · rw [hd]
    exact powers (Or.inr rfl) hs
  · rw [hd, show (8:ℕ) = 2^3 by decide, ← pow_mul]
    exact powers (Or.inl rfl) (smooth_mul (smooth_digit (by decide) (by decide)) hs)

end OMA.R_oeis_a175424_R1_H2_R3

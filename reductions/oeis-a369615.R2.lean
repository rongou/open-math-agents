import OMAStatements.S_oeis_a369615

/-!
# Large terms of OEIS A369615

Credit: @vick33. The odd-part identities build on the earlier reduction in
lefttosolve2/open-math-agents#114689. The structural classification below uses
the odd geometric cofactors of both neighbours under odd exponentiation.
-/

namespace OMA.R_oeis_a369615_R2

open OMA.S_oeis_a369615

lemma oddPart_mul_pow_two {m : ℕ} (_hm : m ≠ 0) :
    oddPart m * 2 ^ m.factorization 2 = m := by
  unfold oddPart
  exact Nat.div_mul_cancel (Nat.ordProj_dvd m 2)

lemma oddPart_odd {m : ℕ} (hm : m ≠ 0) : Odd (oddPart m) := by
  rw [Nat.odd_iff]
  by_contra h
  have h2 : 2 ∣ oddPart m := by omega
  have hord : 2 ^ m.factorization 2 ∣ m := Nat.ordProj_dvd m 2
  have hmul : 2 ^ (m.factorization 2 + 1) ∣ m := by
    rw [pow_succ, mul_comm]
    obtain ⟨t, ht⟩ := h2
    refine ⟨t, ?_⟩
    have := oddPart_mul_pow_two hm
    rw [ht] at this
    linarith
  have hle : m.factorization 2 + 1 ≤ m.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hm).mp hmul
  omega

lemma oddPart_of_odd {m : ℕ} (hodd : Odd m) : oddPart m = m := by
  have hndvd : ¬ 2 ∣ m := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  have h0 : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
  unfold oddPart
  simp [h0]

lemma oddPart_eq_of_eq_mul_pow_two {m t a : ℕ} (ht : Odd t) (hm : m = t * 2 ^ a) :
    oddPart m = t := by
  have ht0 : t ≠ 0 := by
    obtain ⟨k, rfl⟩ := ht
    omega
  have hm0 : m ≠ 0 := by rw [hm]; positivity
  have h1 := oddPart_mul_pow_two hm0
  have ho := oddPart_odd hm0
  have ha : m.factorization 2 = a := by
    rw [hm, Nat.factorization_mul ht0 (by positivity), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by obtain ⟨k, rfl⟩ := ht; omega),
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, zero_add]
  rw [ha] at h1
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num : 0 < 2) a) (h1.trans hm)

lemma oddPart_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    oddPart (a * b) = oddPart a * oddPart b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have h1 := oddPart_mul_pow_two ha
  have h2 := oddPart_mul_pow_two hb
  have h3 : a * b = (oddPart a * oddPart b) * 2 ^ (a.factorization 2 + b.factorization 2) := by
    rw [pow_add]
    calc
      a * b = (oddPart a * 2 ^ a.factorization 2) * (oddPart b * 2 ^ b.factorization 2) := by
        rw [h1, h2]
      _ = (oddPart a * oddPart b) * (2 ^ a.factorization 2 * 2 ^ b.factorization 2) := by ring
  exact oddPart_eq_of_eq_mul_pow_two ((oddPart_odd ha).mul (oddPart_odd hb)) h3

/-- One of the two even neighbours of an odd integer is twice an odd integer. -/
private theorem adjacent_bound {x c : ℕ} (hx : Odd x)
    (hlo : oddPart (x-1) ≤ c) (hhi : oddPart (x+1) ≤ c) : x ≤ 2*c+1 := by
  have two_single (n : ℕ) (hn : n%4=2) : oddPart n=n/2 := by
    apply oddPart_eq_of_eq_mul_pow_two (a:=1)
    · rw [Nat.odd_iff]; omega
    · norm_num; omega
  rw [Nat.odd_iff] at hx
  by_cases h : x%4=3
  · rw [two_single (x-1) (by omega)] at hlo
    omega
  · rw [two_single (x+1) (by omega)] at hhi
    omega

private def geom (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => geom x j + x^(2*j)

private theorem geom_pos {x j : ℕ} (hx : 0 < x) (hj : 0 < j) : 0 < geom x j := by
  cases j with
  | zero => omega
  | succ j => simp only [geom]; positivity

private theorem geom_identity (z j : ℕ) :
    (z+1)^(2*j+1) = (z+1)+z*(z+1)*(z+2)*geom (z+1) j := by
  induction j with
  | zero => simp [geom]
  | succ j ih =>
    rw [geom,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    calc
      (z+1)^(2*j+1)*(z+1)^2 =
          (z+1)^(2*j+1)+z*(z+1)*(z+2)*(z+1)^(2*j) := by rw [pow_succ]; ring
      _ = _ := by rw [ih]; ring

/-- If an odd proper power of an odd base has prime odd parts on both sides,
then its base is 3. The base need not be prime. -/
theorem odd_power_base {x j : ℕ} (hx : Odd x) (hx3 : 3 ≤ x) (hj : 0 < j)
    (hm : (oddPart (x^(2*j+1)-1)).Prime)
    (hp : (oddPart (x^(2*j+1)+1)).Prime) : x=3 := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
  change Odd (z+1) at hx
  change 3 ≤ z+1 at hx3
  let g := geom (z+1) j
  have hg : 0 < g := geom_pos (by omega) hj
  let u := 1+(z+1)*(z+2)*g
  let v := 1+z*(z+1)*g
  have hz : 0 < z := by omega
  have hu : 1 < u := by
    have hp : 0 < (z+1)*(z+2)*g := by positivity
    dsimp [u]; omega
  have hv : 1 < v := by
    have hp : 0 < z*(z+1)*g := by positivity
    dsimp [v]; omega
  have he : Even z := by rw [Nat.even_iff]; rw [Nat.odd_iff] at hx; omega
  have huodd : Odd u := by
    obtain ⟨a,ha⟩ := he
    refine ⟨(z+1)*(a+1)*g,?_⟩
    dsimp [u]; rw [ha]; ring
  have hvodd : Odd v := by
    obtain ⟨a,ha⟩ := he
    refine ⟨a*(z+1)*g,?_⟩
    dsimp [v]; rw [ha]; ring
  have hmfac : (z+1)^(2*j+1)-1=z*u := by
    rw [geom_identity]
    change (z+1+z*(z+1)*(z+2)*g)-1=z*(1+(z+1)*(z+2)*g)
    rw [show z+1+z*(z+1)*(z+2)*g-1=z+z*(z+1)*(z+2)*g by omega]
    ring
  have hpfac : (z+1)^(2*j+1)+1=(z+2)*v := by
    rw [geom_identity]; dsimp [v,g]; ring
  change (oddPart ((z+1)^(2*j+1)-1)).Prime at hm
  change (oddPart ((z+1)^(2*j+1)+1)).Prime at hp
  rw [hmfac,oddPart_mul (by omega) (by omega),oddPart_of_odd huodd] at hm
  rw [hpfac,oddPart_mul (by omega) (by omega),oddPart_of_odd hvodd] at hp
  have hzm : oddPart z=1 := by
    by_contra hn
    exact Nat.not_prime_mul hn (by omega) hm
  have hzp : oddPart (z+2)=1 := by
    by_contra hn
    exact Nat.not_prime_mul hn (by omega) hp
  have bound := adjacent_bound (c:=1) hx (by simpa using hzm.le) (by simpa using hzp.le)
  omega
lemma nine_pow_mod_eight (n : ℕ) : 9 ^ n % 8 = 1 := by
  induction n with
  | zero => norm_num
  | succ t ih => rw [pow_succ, Nat.mul_mod, ih]


lemma three_pow_mod_eight (n : ℕ) : 3 ^ n % 8 = 1 ∨ 3 ^ n % 8 = 3 := by
  induction n with
  | zero => left; norm_num
  | succ k ih =>
    rw [pow_succ]
    rcases ih with h | h <;> [right; left] <;> omega


lemma three_pow_add_one_not_pow_two {r : ℕ} (hr : 2 ≤ r) :
    oddPart (3 ^ r + 1) ≠ 1 := by
  intro h1
  have hne : 3 ^ r + 1 ≠ 0 := by positivity
  have hmul := oddPart_mul_pow_two hne
  rw [h1, one_mul] at hmul
  have hge : 9 ≤ 3 ^ r := by
    calc
      9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hv : 3 ≤ (3 ^ r + 1).factorization 2 := by
    by_contra hlt
    have hle : (3 ^ r + 1).factorization 2 ≤ 2 := by omega
    have : 2 ^ (3 ^ r + 1).factorization 2 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hle
    omega
  have hd8 : 8 ∣ 3 ^ r + 1 := by
    rw [← hmul]
    have : 2 ^ 3 ∣ 2 ^ (3 ^ r + 1).factorization 2 := Nat.pow_dvd_pow 2 hv
    simpa using this
  have hmod := three_pow_mod_eight r
  omega


lemma three_pow_sub_one_not_pow_two {r : ℕ} (hr : 3 ≤ r) :
    oddPart (3 ^ r - 1) ≠ 1 := by
  intro h1
  have hge27 : 27 ≤ 3 ^ r := by
    calc
      27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hne : 3 ^ r - 1 ≠ 0 := by omega
  have hmul := oddPart_mul_pow_two hne
  rw [h1, one_mul] at hmul
  have hv : 3 ≤ (3 ^ r - 1).factorization 2 := by
    by_contra hlt
    have hle : (3 ^ r - 1).factorization 2 ≤ 2 := by omega
    have : 2 ^ (3 ^ r - 1).factorization 2 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hle
    omega
  have hd8 : 8 ∣ 3 ^ r - 1 := by
    rw [← hmul]
    have : 2 ^ 3 ∣ 2 ^ (3 ^ r - 1).factorization 2 := Nat.pow_dvd_pow 2 hv
    simpa using this
  have hmod1 : 3 ^ r % 8 = 1 := by
    have := three_pow_mod_eight r
    omega
  have heven : Even r := by
    by_contra hno
    have hodd : Odd r := Nat.not_even_iff_odd.mp hno
    obtain ⟨j, rfl⟩ := hodd
    have h3 : 3 ^ (2 * j + 1) % 8 = 3 := by
      have hsq : 3 ^ (2 * j) % 8 = 1 := by
        rw [pow_mul]
        simpa using nine_pow_mod_eight j
      rw [pow_succ, Nat.mul_mod, hsq]
    rw [h3] at hmod1
    norm_num at hmod1
  obtain ⟨m, rfl⟩ := heven
  have hm2 : 2 ≤ m := by omega
  have hfact : 3 ^ (m + m) - 1 = (3 ^ m - 1) * (3 ^ m + 1) := by
    have h1m : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
    zify [h1m, Nat.one_le_pow (m + m) 3 (by norm_num)]
    rw [pow_add]
    ring
  have hprod : oddPart (3 ^ (m + m) - 1) = oddPart (3 ^ m - 1) * oddPart (3 ^ m + 1) := by
    rw [hfact]
    exact oddPart_mul (by
      have : 9 ≤ 3 ^ m := le_trans (by norm_num : 9 = 3 ^ 2).le (Nat.pow_le_pow_right (by norm_num) hm2)
      omega) (by positivity)
  rw [h1] at hprod
  have hplus1 : oddPart (3 ^ m + 1) = 1 := by
    have := eq_comm.mp hprod
    exact (mul_eq_one.mp this).2
  exact three_pow_add_one_not_pow_two hm2 hplus1


lemma three_dvd_oddPart {m : ℕ} (hm : m ≠ 0) (h3 : 3 ∣ m) : 3 ∣ oddPart m := by
  have hmul := oddPart_mul_pow_two hm
  have hcop : Nat.Coprime 3 (2 ^ m.factorization 2) :=
    (by decide : Nat.Coprime 3 2).pow_right _
  exact hcop.dvd_of_dvd_mul_right (hmul.symm ▸ h3)


private theorem even_term_small {q : ℕ} (he : Even q) (h0 : 4 < q)
    (h3 : ¬ 3 ∣ q) (hm : (oddPart (q-1)).Prime) (hp : (oddPart (q+1)).Prime) : False := by
  have hdiv : 3 ∣ q-1 ∨ 3 ∣ q+1 := by omega
  obtain ⟨t,ht⟩ := he
  have om : Odd (q-1) := ⟨t-1, by omega⟩
  have op : Odd (q+1) := ⟨t, by omega⟩
  rw [oddPart_of_odd om] at hm
  rw [oddPart_of_odd op] at hp
  rcases hdiv with hd | hd
  · rcases hm.eq_one_or_self_of_dvd 3 hd with h|h <;> omega
  · rcases hp.eq_one_or_self_of_dvd 3 hd with h|h <;> omega

/-- A square prime power with both prime odd parts is at most 81. -/
theorem square_bound {p j : ℕ} (hprime : p.Prime) (hj : 0 < j) (ho : Odd p)
    (hm : (oddPart ((p^j)^2-1)).Prime) : (p^j)^2 ≤ 81 := by
  by_contra! hbig
  let x := p^j
  have hxbig : 9 < x := by
    change 81 < x^2 at hbig
    contrapose! hbig
    exact le_trans (Nat.pow_le_pow_left hbig 2) (by decide)
  have hx : Odd x := ho.pow
  have hf : x^2-1=(x-1)*(x+1) := by
    zify [show 1 ≤ x by omega, show 1 ≤ x^2 from Nat.one_le_pow 2 x (by omega)]
    ring
  change (oddPart (x^2-1)).Prime at hm
  rw [hf,oddPart_mul (by omega) (by omega)] at hm
  by_cases hp : p=3
  · subst p
    have hj3 : 3 ≤ j := by
      by_contra! hle
      have h := Nat.pow_le_pow_right (by decide : 0 < 3) (show j≤2 by omega)
      change 9 < 3^j at hxbig
      norm_num at h
      omega
    rcases Nat.prime_mul_iff.mp hm with h|h
    · exact three_pow_add_one_not_pow_two (by omega) h.2
    · exact three_pow_sub_one_not_pow_two hj3 h.2
  · have hnot : ¬ 3 ∣ x := by
      intro hd
      have hdp := Nat.prime_three.dvd_of_dvd_pow hd
      rcases hprime.eq_one_or_self_of_dvd 3 hdp with he|he <;> omega
    have hr : x^2%3=1 := by
      rw [pow_two,Nat.mul_mod]
      rcases (show x%3=1 ∨ x%3=2 by omega) with h|h <;> rw [h]
    have hpos : 1 < x^2 := by nlinarith
    have hd := three_dvd_oddPart (show x^2-1 ≠ 0 by omega) (by omega)
    rw [hf,oddPart_mul (by omega) (by omega)] at hd
    have he : oddPart (x-1)*oddPart (x+1)=3 :=
      (hm.eq_one_or_self_of_dvd 3 hd).resolve_left (by decide) |>.symm
    have ha : oddPart (x-1) ∣ 3 := he ▸ dvd_mul_right _ _
    have hb : oddPart (x+1) ∣ 3 := he ▸ dvd_mul_left _ _
    have := adjacent_bound hx (Nat.le_of_dvd (by decide : 0<3) ha)
      (Nat.le_of_dvd (by decide : 0<3) hb)
    omega

/-- The nonprime terms above 81 have exact shape 3^ℓ with ℓ an odd prime. -/
theorem classify_large {q : ℕ} (hq : q ∈ terms) (hbig : 81 < q) :
    q.Prime ∨ ∃ l : ℕ, l.Prime ∧ Odd l ∧ q=3^l := by
  obtain ⟨hpp,hm,hp⟩ := hq
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p,k,pp,hk,rfl⟩ := hpp
  by_cases hp2 : p=2
  · subst p
    have h3 : ¬ 3 ∣ 2^k := fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    exact (even_term_small (even_two.pow_of_ne_zero (by omega)) (by omega) h3 hm hp).elim
  have hpo : Odd p := Nat.odd_iff.mpr (pp.eq_two_or_odd.resolve_left hp2)
  have hp3 : 3 ≤ p := by have := pp.two_le; omega
  by_cases hk1 : k=1
  · left; simpa [hk1] using pp
  rcases Nat.even_or_odd k with ⟨j,hj⟩ | hko
  · have he : p^k=(p^j)^2 := by rw [← pow_mul,hj]; congr 1; omega
    rw [he] at hm hbig
    exact (Nat.not_lt_of_ge (square_bound pp (by omega) hpo hm) hbig).elim
  · obtain ⟨j,hj⟩ := hko
    have he : p=3 := odd_power_base hpo hp3 (show 0<j by omega) (by simpa [← hj] using hm) (by simpa [← hj] using hp)
    subst p
    refine Or.inr ⟨k,?_,⟨j,hj⟩,rfl⟩
    by_contra hn
    let r := k.minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hrd : r ∣ k := Nat.minFac_dvd _
    have hlt : r<k := by
      have hrle := Nat.le_of_dvd hk hrd
      exact lt_of_le_of_ne hrle (fun e => hn (e ▸ hr))
    obtain ⟨t,ht⟩ := hrd
    have ht2 : 2 ≤ t := by
      by_contra! h
      interval_cases t <;> simp_all
    have hr2 : r≠2 := by
      intro h; rw [h] at ht; omega
    obtain ⟨s,hs⟩ := Nat.odd_iff.mpr (hr.eq_two_or_odd.resolve_left hr2)
    have hes : 3^k=(3^t)^(2*s+1) := by rw [←pow_mul,←hs,ht,Nat.mul_comm t r]
    have h9 := Nat.pow_le_pow_right (by decide : 0<3) ht2
    have hbase : 3^t=3 := odd_power_base (show Odd (3^t) from (by decide : Odd 3).pow)
      (by norm_num at h9; omega) (show 0<s by have := hr.two_le; omega) (hes ▸ hm) (hes ▸ hp)
    norm_num at h9; omega
private inductive Family | plus | minus | ternary deriving DecidableEq

private def coeff (upper : Bool) : ℕ := if upper then 6 else 3

private def candidate (f : Family) (upper : Bool) (k : ℕ) : ℕ :=
  match f with
  | .plus => coeff upper * 2^k + 1
  | .minus => coeff upper * 2^k - 1
  | .ternary => if upper then (3^k+1)/4 else (3^k-1)/2

private def radix : Family → ℕ
  | .plus | .minus => 2
  | .ternary => 3

private def startExp (f : Family) (upper : Bool) : ℕ :=
  match f with
  | .ternary => 1
  | _ => coeff upper

private def endExp : Family → ℕ
  | .plus => 0
  | .minus => 2
  | .ternary => 3

/-- k repeated modular squarings or cubings, using bounded integer intermediates. -/
private def iterMod (d n b k : ℕ) : ℕ :=
  Nat.rec (b%n) (fun _ x => x^d%n) k

private theorem iterMod_correct (d n b k : ℕ) :
    iterMod d n b k ≡ b^(d^k) [MOD n] := by
  induction k with
  | zero => simpa [iterMod] using Nat.mod_modEq b n
  | succ k ih =>
    change (iterMod d n b k)^d % n ≡ b^(d^(k+1)) [MOD n]
    rw [pow_succ d, pow_mul]
    exact (Nat.mod_modEq _ _).trans (ih.pow _)

/-- Low bits record the tested member and the type of certificate. Higher bits
give an explicit proper divisor or a Fermat witness. -/
private def checkWitness (f : Family) (k code : ℕ) : Bool :=
  let u := code%2==1
  let w := code/4
  let n := candidate f u k
  if code%4 < 2 then 1<w && w<n && n%w==0
  else 0<w && w<n && !(iterMod (radix f) n (w^(startExp f u)) k % n == w^(endExp f)%n)

private theorem exponent_shape (f : Family) (u : Bool) (k : ℕ) (hk : 0<k)
    (ho : f = .ternary → Odd k) :
    ∃ c : ℕ, startExp f u*(radix f)^k=(candidate f u k-1)*c+endExp f := by
  cases f with
  | plus => exact ⟨1,by simp [candidate,startExp,radix,endExp]⟩
  | minus =>
    refine ⟨1,?_⟩
    have hc : 3 ≤ coeff u := by cases u <;> decide
    have hpow : 0 < 2^k := by positivity
    simp only [candidate,startExp,radix,endExp,mul_one]
    have hge : 2 ≤ coeff u*2^k := by nlinarith
    omega
  | ternary =>
    have oddk := ho rfl
    have hge : 3 ≤ 3^k := le_trans (by decide : 3 ≤ 3^1) (Nat.pow_le_pow_right (by decide) hk)
    have hmod : 3^k%4=3 := by
      obtain ⟨j,rfl⟩ := oddk
      rw [pow_succ,pow_mul,Nat.mul_mod]
      have h9 := nine_pow_mod_eight j
      change 9^j%8=1 at h9
      change (9^j%4*(3%4))%4=3
      omega
    cases u <;> simp only [candidate,startExp,radix,endExp,one_mul,Bool.false_eq_true,
      if_false,if_true]
    · exact ⟨2,by omega⟩
    · exact ⟨4,by omega⟩

private theorem witness_sound {f : Family} {k code : ℕ} (hk : 0<k)
    (ho : f = .ternary → Odd k) (hc : checkWitness f k code=true) :
    ¬ ((candidate f false k).Prime ∧ (candidate f true k).Prime) := by
  intro both
  let u := code%2==1
  let w := code/4
  let n := candidate f u k
  have hn : n.Prime := by
    change (candidate f u k).Prime
    cases u <;> first | exact both.1 | exact both.2
  by_cases kind : code%4<2
  · simp only [checkWitness,if_pos kind,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
    have hw : w ∣ n := Nat.dvd_of_mod_eq_zero hc.2
    have he := hn.eq_one_or_self_of_dvd w hw
    change (1<w ∧ w<n) ∧ _ at hc
    omega
  · simp only [checkWitness,if_neg kind,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      beq_eq_false_iff_ne] at hc
    change (0<w ∧ w<n) ∧ _ at hc
    have hcop : w.Coprime n := (hn.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hc.1.1 hc.1.2)).symm
    have hf := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hn] at hf
    obtain ⟨c,he⟩ := exponent_shape f u k hk ho
    have hi := iterMod_correct (radix f) n (w^(startExp f u)) k
    rw [←pow_mul,he,pow_add,pow_mul] at hi
    have hp : (w^(n-1))^c * w^(endExp f) ≡ w^(endExp f) [MOD n] := by
      simpa using (hf.pow c).mul_right (w^(endExp f))
    exact hc.2 (hi.trans hp)
private def plusCodes : Array ℕ := #[
  0x0,
  0x50000150004f00001c00005000034000070000f40000500001c0015b000b5c0000500001500000000000,
  0x500001c0000747d6740000500019c0006740001c000050000340000700001d0000500001c0000740004c,
  0x50000340000700010c0000500001c0000b00002d000050034b40006100001c00005000034000070005bc,
  0x50061fc0000b00001c000050000340000700043c0000500001c0000740004c000050000150001d00001c,
  0x500001c0001d000075000050051ac0006b00001c00005000034000070000f40000500001c00065002764,
  0x50000340000700001d0000500001c007b500004c000050003040006100001c000050000340000700001d,
  0x500010c004ff00001c000050000340000700769c0000500001c0000b001f2400005002fec0003500001c]

private def minusCodes : Array ℕ := #[
  0x0,
  0x650006bc000050000150002f00131c0000500668c0001300002c000050000340004700011d00000000000,
  0x17000094000050000340000d40002c00005000015002410009050000500005c000350000d50000500002c,
  0x13700002c00005000fec0001300005c000050000340000d4000f40000500002c0001d0000bc0000500041c,
  0x1d000075000050000150481d023ac40000500002c000ef0002cc000050000340013d0000ec00005000015,
  0x1300004d0000500002c00017000a54000050059d4000350000d5000050000154530500002c00005000034,
  0x13300059c0000500092c0001d000075000050000340000d40002c000050004e4001395f3145000050000bc,
  0xd4ba5d40000500005c0001740002c000050000150002f000094000050000340000d4000f40000500002c]

private def ternaryCodes : Array ℕ := #[
  0x0,
  0x2ab0000000003b00000000000000000000000000000002f000000000000000000063d0000000074f000000,
  0x4c700000000000000000001af0000000005300000000000000000047fb4000000000000000000000000000,
  0x16f40000000c7340000000000000000000000000000006b0000000000000000000000000000,
  0x103394000000000000000000000000000001b7400000003554000000000000000035fad00000000000000000,
  0xb30000000000000000000000000000000a700000000000000000,
  0x44300000000283400000000000000000026b4000005cc3b4000000000000000012b57000000,
  0x16d3000000000000000000000000000000000000000000000000000000000000000000000000000e3000000]

private def shortCheck (f : Family) (k : ℕ) : Bool :=
  let codes := match f with
    | .plus => plusCodes
    | .minus => minusCodes
    | .ternary => ternaryCodes
  checkWitness f k ((codes[k/16]! >>> (22*(k%16))) % 4194304)

private theorem shortCheck_sound {f : Family} {k : ℕ} (hk : 0<k) (ho : f=.ternary → Odd k)
    (hc : shortCheck f k=true) :
    ¬ ((candidate f false k).Prime ∧ (candidate f true k).Prime) :=
  witness_sound hk ho hc

private def shortRow (k : ℕ) : Bool :=
  (decide (k<18) || (shortCheck .plus k && shortCheck .minus k)) &&
    (decide (k<17) || decide (¬k.Prime) || shortCheck .ternary k)

private def shortBlock (j : ℕ) : Bool := (List.range 16).all (fun i => shortRow (16*j+i))

set_option maxRecDepth 100000 in
private theorem shortBlocks : (j : ℕ) → j < 8 → shortBlock j=true
  | 0,_ => by decide +kernel
  | 1,_ => by decide +kernel
  | 2,_ => by decide +kernel
  | 3,_ => by decide +kernel
  | 4,_ => by decide +kernel
  | 5,_ => by decide +kernel
  | 6,_ => by decide +kernel
  | 7,_ => by decide +kernel
  | j+8,h => by omega

private theorem shortCoverage {k : ℕ} (hk : k<128) : shortRow k = true := by
  have hh := shortBlocks (k/16) (by omega)
  simp only [shortBlock,List.all_eq_true,List.mem_range] at hh
  have hi := hh (k%16) (Nat.mod_lt _ (by decide))
  rwa [show 16*(k/16)+k%16=k by omega] at hi

private theorem shortOrdinary {k : ℕ} (hlo : 18≤k) (hhi : k<128) :
    (¬ ((candidate .plus false k).Prime ∧ (candidate .plus true k).Prime)) ∧
    (¬ ((candidate .minus false k).Prime ∧ (candidate .minus true k).Prime)) := by
  have h := shortCoverage hhi
  simp only [shortRow,Bool.and_eq_true] at h
  have hbits := h.1
  simp [Nat.not_lt_of_ge hlo] at hbits
  exact ⟨shortCheck_sound (by omega) (by intro h; cases h) hbits.1,
    shortCheck_sound (by omega) (by intro h; cases h) hbits.2⟩

private theorem shortTernary {k : ℕ} (hlo : 17≤k) (hhi : k<128) (hp : k.Prime)
    (ho : Odd k) : ¬ ((candidate .ternary false k).Prime ∧ (candidate .ternary true k).Prime) := by
  have h := shortCoverage hhi
  simp only [shortRow,Bool.and_eq_true] at h
  have hbits := h.2
  simp [Nat.not_lt_of_ge hlo,hp] at hbits
  exact shortCheck_sound (by omega) (fun _ => ho) hbits
private theorem prime_cases {q : ℕ} (ht : q ∈ terms) (hq : q.Prime) (hb : 1594323 < q) :
    ∃ k : ℕ, 18≤k ∧
      ((q=candidate .plus true k ∧ (candidate .plus false k).Prime) ∨
       (q=candidate .minus true k ∧ (candidate .minus false k).Prime)) := by
  obtain ⟨_,hm,hp⟩ := ht
  have hn3 : ¬3 ∣ q := by
    intro h
    rcases hq.eq_one_or_self_of_dvd 3 h with h|h <;> omega
  have factor_pair (n : ℕ) (hn : 0 < n) (h3 : 3 ∣ n) (hprime : (oddPart n).Prime)
      (hbig : 1594322 < n) : ∃ k, 18≤k ∧ n=6*2^k := by
    have d := three_dvd_oddPart (by omega) h3
    have he : oddPart n=3 := ((hprime.eq_one_or_self_of_dvd 3 d).resolve_left (by decide)).symm
    let a := n.factorization 2
    have heq : 3*2^a=n := by simpa only [a,he] using oddPart_mul_pow_two (m:=n) (by omega)
    have ha : 19≤a := by
      by_contra! h
      have hh := Nat.pow_le_pow_right (by decide : 0<2) (show a≤18 by omega)
      norm_num at hh; omega
    refine ⟨a-1,by omega,?_⟩
    rw [show a=(a-1)+1 by omega,pow_succ] at heq
    omega
  rcases (show 3 ∣ q-1 ∨ 3 ∣ q+1 by omega) with hd|hd
  · obtain ⟨k,hk,hval⟩ := factor_pair (q-1) (by omega) hd hm (by omega)
    have even : Even (2^k) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨t,he⟩ := even
    have heq : q=candidate .plus true k := by simp [candidate,coeff]; omega
    have eodd : Odd (3*2^k+1) := ⟨3*t,by omega⟩
    have hsplit : q+1=(3*2^k+1)*2^1 := by omega
    rw [oddPart_eq_of_eq_mul_pow_two eodd hsplit] at hp
    exact ⟨k,hk,Or.inl ⟨heq,hp⟩⟩
  · obtain ⟨k,hk,hval⟩ := factor_pair (q+1) (by omega) hd hp (by omega)
    have even : Even (2^k) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨t,he⟩ := even
    have heq : q=candidate .minus true k := by simp [candidate,coeff]; omega
    have hpos : 0<2^k := by positivity
    have eodd : Odd (3*2^k-1) := ⟨3*t-1,by omega⟩
    have hsplit : q-1=(3*2^k-1)*2^1 := by omega
    rw [oddPart_eq_of_eq_mul_pow_two eodd hsplit] at hm
    exact ⟨k,hk,Or.inr ⟨heq,hm⟩⟩

private theorem ternary_cases {l : ℕ} (hl : Odd l) (hst : 3^l ∈ terms) :
    (candidate .ternary false l).Prime ∧ (candidate .ternary true l).Prime := by
  obtain ⟨j,hj⟩ := hl
  have he : 3^l%8=3 := by
    rw [hj,pow_succ,pow_mul,Nat.mul_mod]
    change (9^j%8*(3%8))%8=3
    rw [nine_pow_mod_eight]
  have h3 : 3 ≤ 3^l := le_trans (by decide : 3 ≤ 3^1) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨_,hm,hp⟩ := hst
  have hm' : oddPart (3^l-1)=(3^l-1)/2 :=
    oddPart_eq_of_eq_mul_pow_two (a:=1) (by rw [Nat.odd_iff];omega) (by norm_num;omega)
  have hp' : oddPart (3^l+1)=(3^l+1)/4 :=
    oddPart_eq_of_eq_mul_pow_two (a:=2) (by rw [Nat.odd_iff];omega) (by norm_num;omega)
  rw [hm'] at hm
  rw [hp'] at hp
  exact ⟨hm,hp⟩

/-- Above the last known term those three ordinary prime pairs exhaust the
possibilities, with an explicit scale for each one. -/
private theorem routes {q : ℕ} (ht : q ∈ terms) (hb : 1594323 < q) :
    (∃ k : ℕ, 18≤k ∧ q=candidate .plus true k ∧
      (candidate .plus false k).Prime ∧ (candidate .plus true k).Prime) ∨
    (∃ k : ℕ, 18≤k ∧ q=candidate .minus true k ∧
      (candidate .minus false k).Prime ∧ (candidate .minus true k).Prime) ∨
    (∃ l : ℕ, 17≤l ∧ l.Prime ∧ Odd l ∧ q=3^l ∧
      (candidate .ternary false l).Prime ∧ (candidate .ternary true l).Prime) := by
  rcases classify_large ht (by omega) with hq|⟨l,hl,ho,he⟩
  · obtain ⟨k,hk,h|h⟩ := prime_cases ht hq hb
    · exact Or.inl ⟨k,hk,h.1,h.2,h.1 ▸ hq⟩
    · exact Or.inr (Or.inl ⟨k,hk,h.1,h.2,h.1 ▸ hq⟩)
  · have hlo : 13 < l := by
      by_contra! h
      have hh := Nat.pow_le_pow_right (by decide : 0<3) h
      norm_num at hh; omega
    have h17 : 17≤l := by
      by_contra! h
      interval_cases l <;> norm_num at hl
    exact Or.inr (Or.inr ⟨l,h17,hl,ho,he,ternary_cases ho (he ▸ ht)⟩)
private theorem residue_power {L k : ℕ} (_hL : 0<L) :
    2^k ≡ 2^(k%L) [MOD 2^L-1] := by
  let m := 2^L-1
  have hm : 2^L ≡ 1 [MOD m] := by
    have hpos : 0 < 2^L := by positivity
    have he : 2^L = 1+m := by dsimp [m];omega
    rw [he]
    simp [Nat.ModEq]
  calc
    2^k = 2^(L*(k/L)+k%L) := by rw [Nat.div_add_mod]
    _ = (2^L)^(k/L)*2^(k%L) := by rw [pow_add,pow_mul]
    _ ≡ 2^(k%L) [MOD m] := by simpa using (hm.pow (k/L)).mul_right (2^(k%L))

/-- Every period up to the exponent can be used, since its Mersenne modulus
is smaller than either prime. -/
theorem ordinary_sieve {plus : Bool} {k L : ℕ} (hL : 0<L) (hLk : L≤k)
    (hp : if plus then (3*2^k+1).Prime ∧ (6*2^k+1).Prime
        else (3*2^k-1).Prime ∧ (6*2^k-1).Prime) :
    (let m := 2^L-1
     let x := 3*2^(k%L)
     let y := 6*2^(k%L)
     if plus then Nat.Coprime (x+1) m ∧ Nat.Coprime (y+1) m
     else Nat.Coprime (x-1) m ∧ Nat.Coprime (y-1) m) := by
  let m := 2^L-1
  have hpow : 2^L ≤ 2^k := Nat.pow_le_pow_right (by decide) hLk
  have hL2 : 2 ≤ 2^L := le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by decide) hL)
  have hmpos : 0 < m := by dsimp [m];omega
  have hbase := residue_power (k:=k) hL
  have hsmall : 0<2^(k%L) := by positivity
  have keep {a b : ℕ} (h : a ≡ b [MOD m]) (ha : a.Prime) (hb : m<a) : b.Coprime m := by
    have hc : a.Coprime m := ha.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hmpos hb)
    change b.gcd m=1
    rw [← h.gcd_eq]; exact hc
  have h3 := hbase.mul_left 3
  have h6 := hbase.mul_left 6
  cases plus with
  | false =>
    change (3*2^k-1).Prime ∧ (6*2^k-1).Prime at hp
    change (3*2^(k%L)-1).Coprime m ∧ (6*2^(k%L)-1).Coprime m
    exact ⟨keep (h3.sub_right (by omega) (by omega)) hp.1 (by dsimp [m];omega),
      keep (h6.sub_right (by omega) (by omega)) hp.2 (by dsimp [m];omega)⟩
  | true =>
    change (3*2^k+1).Prime ∧ (6*2^k+1).Prime at hp
    change (3*2^(k%L)+1).Coprime m ∧ (6*2^(k%L)+1).Coprime m
    exact ⟨keep (h3.add_right 1) hp.1 (by dsimp [m];omega),
      keep (h6.add_right 1) hp.2 (by dsimp [m];omega)⟩

/-- The remaining finite certificate. Each clause excludes an ordinary
prime pair for a specified exponent. -/
def H1 : Prop :=
  (∀ k : Fin 7000, 128≤k.val → ¬ ((3*2^k.val+1).Prime ∧ (6*2^k.val+1).Prime)) ∧
  (∀ k : Fin 7000, 128≤k.val → ¬ ((3*2^k.val-1).Prime ∧ (6*2^k.val-1).Prime)) ∧
  (∀ l : Fin 4501, 128≤l.val → l.val.Prime →
    ¬ (((3^l.val-1)/2).Prime ∧ ((3^l.val+1)/4).Prime))

/-- The positive-sign prime-pair tail, restricted by a period-5040 sieve. -/
def H2 : Prop := ∀ k : ℕ, 7000≤k → (3*2^(k%5040)+1).Coprime (2^5040-1) ∧
  (6*2^(k%5040)+1).Coprime (2^5040-1) →
  ¬ ((3*2^k+1).Prime ∧ (6*2^k+1).Prime)

/-- The negative-sign prime-pair tail, restricted by a period-5040 sieve. -/
def H3 : Prop := ∀ k : ℕ, 7000≤k → (3*2^(k%5040)-1).Coprime (2^5040-1) ∧
  (6*2^(k%5040)-1).Coprime (2^5040-1) →
  ¬ ((3*2^k-1).Prime ∧ (6*2^k-1).Prime)

/-- Only odd prime exponents can contribute to the power-of-three tail. -/
def H4 : Prop := ∀ l : ℕ, 4500<l → l.Prime →
  ¬ (((3^l-1)/2).Prime ∧ ((3^l+1)/4).Prime)

section Consequences

private def casesAbove (b t q : ℕ) : Prop :=
  (∃ k : ℕ, b≤k ∧ q=candidate .plus true k ∧
    (candidate .plus false k).Prime ∧ (candidate .plus true k).Prime) ∨
  (∃ k : ℕ, b≤k ∧ q=candidate .minus true k ∧
    (candidate .minus false k).Prime ∧ (candidate .minus true k).Prime) ∨
  (∃ l : ℕ, t≤l ∧ l.Prime ∧ q=3^l ∧
    (candidate .ternary false l).Prime ∧ (candidate .ternary true l).Prime)

private theorem checkedCases {q : ℕ} (ht : q∈terms) (hb : 1594323<q) :
    casesAbove 128 128 q := by
  rcases routes ht hb with ⟨k,hk,he,hp⟩|⟨k,hk,he,hp⟩|⟨l,hl,hlp,ho,he,hp⟩
  · exact Or.inl ⟨k,le_of_not_gt (fun h => (shortOrdinary hk h).1 hp),he,hp⟩
  · exact Or.inr (Or.inl ⟨k,le_of_not_gt (fun h => (shortOrdinary hk h).2 hp),he,hp⟩)
  · exact Or.inr (Or.inr ⟨l,le_of_not_gt (fun h => shortTernary hl h hlp ho hp),hlp,he,hp⟩)

private theorem finiteCases (hf : H1) {q : ℕ} (ht : q∈terms) (hb : 1594323<q) :
    casesAbove 7000 4501 q := by
  rcases checkedCases ht hb with ⟨k,hk,he,hp⟩|⟨k,hk,he,hp⟩|⟨l,hl,hlp,he,hp⟩
  · exact Or.inl ⟨k,le_of_not_gt (fun h => hf.1 ⟨k,h⟩ hk hp),he,hp⟩
  · exact Or.inr (Or.inl ⟨k,le_of_not_gt (fun h => hf.2.1 ⟨k,h⟩ hk hp),he,hp⟩)
  · exact Or.inr (Or.inr ⟨l,le_of_not_gt (fun h => hf.2.2 ⟨l,h⟩ hl hlp hp),hlp,he,hp⟩)

private theorem size_of_cases {b t q N : ℕ} (cases : casesAbove b t q)
    (h2 : N<6*2^b-1) (h3 : N<3^t) : N<q := by
  rcases cases with ⟨k,hk,rfl,_⟩|⟨k,hk,rfl,_⟩|⟨l,hl,_,rfl,_⟩
  · change N<6*2^k+1
    have := Nat.pow_le_pow_right (by decide : 0<2) hk
    omega
  · change N<6*2^k-1
    have := Nat.pow_le_pow_right (by decide : 0<2) hk
    omega
  · exact lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by decide) hl)

/-- A completely kernel-checked gap above the last listed term. -/
theorem first_gap {q : ℕ} (ht : q∈terms) (hb : 1594323<q) : 10^39<q :=
  size_of_cases (checkedCases ht hb) (by decide +kernel) (by decide +kernel)

/-- The finite certificate alone would extend the gap past the published bound. -/
theorem gap_of_finite (hf : H1) {q : ℕ} (ht : q∈terms) (hb : 1594323<q) : 10^2107<q :=
  size_of_cases (finiteCases hf ht hb) (by decide +kernel) (by decide +kernel)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a369615.main := by
  intro hf ha hs ht q hq
  by_contra! h
  rcases finiteCases hf hq h with ⟨k,hk,_,hp⟩|⟨k,hk,_,hp⟩|⟨l,hl,hlp,_,hp⟩
  · exact ha k hk (ordinary_sieve (plus:=true) (by decide) (by omega) hp) hp
  · exact hs k hk (ordinary_sieve (plus:=false) (by decide) (by omega) hp) hp
  · exact ht l (by omega) hlp hp

end Consequences

end OMA.R_oeis_a369615_R2

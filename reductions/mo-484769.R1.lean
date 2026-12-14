import OMAStatements.S_mo_484769
import Mathlib
-- Credit: @Aranduil
-- uses note #918884
-- The prime-pair construction and use of dyadic parameters build on
-- @PEIWEIWU-AYS's desk notes 918781 and 918884.
namespace OMA.R_mo_484769_R1
open OMA.S_mo_484769 Polynomial Finset

lemma fuel_stable (n k : ℕ) (hk : n ≤ k) : g k n = f n := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    cases n with
    | zero => cases k <;> simp [f,g]
    | succ n =>
      cases k with
      | zero => omega
      | succ k =>
        simp only [f,g]
        apply prod_congr rfl
        intro p hp
        have pl := Nat.le_of_dvd (by omega : 0 < n+1) (Nat.dvd_of_mem_primeFactors hp)
        by_cases p2 : p=2
        · simp [p2]
        · simp only [if_neg p2]
          have pp := (Nat.prime_of_mem_primeFactors hp).two_le
          rw [ih (p-1) (by omega) k (by omega), ih (p-1) (by omega) n (by omega)]

lemma f_factors (n : ℕ) :
    f n = ∏ p ∈ n.primeFactors, (if p=2 then (X:ℤ[X]) else 1+f (p-1))^(n.factorization p) := by
  rw [← fuel_stable n (n+1) (by omega),g]
  apply prod_congr rfl
  intro p hp
  have ppos := (Nat.prime_of_mem_primeFactors hp).two_le
  have pl := Nat.le_of_mem_primeFactors hp
  rw [fuel_stable (p-1) n (by omega)]

lemma f_prime (p : ℕ) (hp : p.Prime) :
    f p = if p=2 then (X:ℤ[X]) else 1+f (p-1) := by
  rw [f_factors, hp.primeFactors,prod_singleton,hp.factorization_self,pow_one]

lemma f_prod (n : ℕ) : f n = n.factorization.prod (fun p e => (f p)^e) := by
  rw [f_factors]
  unfold Finsupp.prod
  apply prod_congr rfl
  intro p hp
  exact congrArg (fun z : ℤ[X] => z^(n.factorization p)) (f_prime p (Nat.prime_of_mem_primeFactors hp)).symm

lemma f_mul {a b : ℕ} (ha : 0<a) (hb : 0<b) : f (a*b) = f a*f b := by
  rw [f_prod (a*b),f_prod a,f_prod b,Nat.factorization_mul ha.ne' hb.ne']
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma f_one : f 1 = 1 := by rw [f_factors]; simp
lemma f_two : f 2 = X := by simp [f_prime 2 Nat.prime_two]
lemma f_pow {a : ℕ} (ha : 0 < a) (k : ℕ) : f (a^k) = f a ^k := by
  induction k with
  | zero => simp [f_one]
  | succ k ih => rw [pow_succ,pow_succ,f_mul (pow_pos ha k) ha,ih]

lemma eval_deriv_props (n : ℕ) (hn : 0 < n) :
    (f n).eval 2 = (n:ℤ) ∧ 0 ≤ (f n).derivative.eval 2 := by
  let S : Submonoid ℤ[X] :=
    { carrier := {P | 0 ≤ P.eval 2 ∧ 0 ≤ P.derivative.eval 2}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change 0 ≤ a.eval 2 ∧ 0 ≤ a.derivative.eval 2 at ha
        change 0 ≤ b.eval 2 ∧ 0 ≤ b.derivative.eval 2 at hb
        simp only [Set.mem_ofPred_eq,eval_mul,derivative_mul,eval_add]
        exact ⟨mul_nonneg ha.1 hb.1,add_nonneg (mul_nonneg ha.2 hb.1) (mul_nonneg ha.1 hb.2)⟩ }
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let Q (p : ℕ) := if p=2 then (X:ℤ[X]) else 1+f (p-1)
    have Qgood (p : ℕ) (hp : p ∈ n.primeFactors) : (Q p).eval 2 = p ∧ Q p ∈ S := by
      have hh := (Nat.prime_of_mem_primeFactors hp).two_le
      have pn := Nat.le_of_mem_primeFactors hp
      by_cases h2 : p=2
      · subst p; simp [Q,S]
      · obtain ⟨ev,der⟩ := ih (p-1) (by omega) (by omega)
        have ev' : (Q p).eval 2 = (p:ℤ) := by
          simp [Q,h2,ev,Nat.cast_sub (show 1≤p by omega)]
        refine ⟨ev', ?_⟩
        change 0 ≤ (Q p).eval 2 ∧ 0 ≤ (Q p).derivative.eval 2
        exact ⟨ev' ▸ Int.natCast_nonneg p, by simpa [Q,h2] using der⟩
    rw [f_factors]
    change (∏ p ∈ n.primeFactors, (Q p)^(n.factorization p)).eval 2 = _ ∧ _
    constructor
    · simp only [eval_prod,eval_pow]
      calc
        _ = ∏ p ∈ n.primeFactors,(p:ℤ)^(n.factorization p) := prod_congr rfl fun p hp => by rw [(Qgood p hp).1]
        _ = n := by exact_mod_cast Nat.prod_factorization_pow_eq_self hn.ne'
    · have hmem : ∏ p ∈ n.primeFactors,(Q p)^(n.factorization p) ∈ S :=
        S.prod_mem fun p hp => S.pow_mem (Qgood p hp).2 _
      exact hmem.2


lemma dyadic_derivative (k t q : ℕ) (ht : 0 < t) (hq : q.Prime)
    (eq : q = 2^(k+1)*t+1) :
    ((k:ℤ)+1)*((q:ℤ)-1) ≤ 2*(f q).derivative.eval 2 := by
  have large : 2 ≤ 2^(k+1)*t := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k+1 by omega)
    have := Nat.mul_le_mul_left (2^(k+1)) ht
    simpa using (by nlinarith : 2 ≤ 2^(k+1)*t)
  have qm : q-1 = 2^(k+1)*t := by omega
  rw [f_prime q hq,if_neg (by omega : q≠2),qm,
    f_mul (pow_pos (by decide) _) ht,f_pow (by decide : 0<2),f_two]
  simp only [derivative_add,derivative_one,zero_add,derivative_mul,
    derivative_X_pow,eval_add,eval_mul,eval_pow,eval_X,eval_C,
    Nat.add_sub_cancel,eval_deriv_props t ht |>.1]
  have zq : (q:ℤ) = 2^(k+1)*(t:ℤ)+1 := by exact_mod_cast eq
  rw [zq]
  push_cast
  have pos := mul_nonneg (show (0:ℤ) ≤ 2^(k+1) by positivity) (eval_deriv_props t ht).2
  rw [pow_succ] at *
  nlinarith

lemma wronskian_negative (d r q k t : ℕ) (hd : 0<d) (hr : 0<r) (ht : 0<t)
    (hq : q.Prime) (eq : q=2^(k+1)*t+1)
    (hk : 4*(f d).derivative.eval 2 < (k:ℤ)+1) : W d (r*q) < 0 := by
  have low := dyadic_derivative k t q ht hq eq
  have qtwo : (2:ℤ) ≤ q := by exact_mod_cast hq.two_le
  have qpos : (0:ℤ) < q-1 := by omega
  have hr' : (0:ℤ) < r := by exact_mod_cast hr
  have hd' : (1:ℤ) ≤ d := by exact_mod_cast hd
  have fd := (eval_deriv_props d hd).2
  have fr := (eval_deriv_props r hr).2
  have fq := (eval_deriv_props q hq.pos).2
  have eqr := (eval_deriv_props r hr).1
  have eqq := (eval_deriv_props q hq.pos).1
  have short : (f d).derivative.eval 2 * q < (f q).derivative.eval 2 := by
    have h := mul_lt_mul_of_pos_right hk qpos
    have p := mul_nonneg fd (show 0 ≤ (q:ℤ)-2 by omega)
    nlinarith
  unfold W
  rw [f_mul hr hq.pos,derivative_mul,eval_add,eval_mul,eval_mul,eqr,eqq]
  push_cast
  have h := mul_lt_mul_of_pos_left short hr'
  have pp := mul_nonneg (mul_nonneg hr'.le fq) (show 0 ≤ (d:ℤ)-1 by omega)
  have pp' := mul_nonneg (mul_nonneg fr (by omega : (0:ℤ)≤q)) (by omega : (0:ℤ)≤d)
  nlinarith

/-- Coprimality needs no separate congruence restrictions on the parameter:
the prime q is already larger than S-R. -/
lemma prime_pair (h R S k n : ℕ) (hh : 0<h) (hR : 0<R) (hrs : R<S) (hn : 0<n)
    (cop : R.Coprime S) (compat : f S = f R+f (S-R))
    (hk : 4*(f (S-R)).derivative.eval 2 < (k:ℤ)+1)
    (hp : (h*R*(2^(k+1)*n)+1).Prime) (hq : (h*S*(2^(k+1)*n)+1).Prime) :
    ∃ a b : ℕ, n < b ∧ 0 < a ∧ 0 < b ∧ ¬ (a+b).Prime ∧
      a.Coprime b ∧ W a b ≠ 0 ∧ f a+f b=f (a+b) := by
  let z := 2^(k+1)*n
  let p := h*R*z+1
  let q := h*S*z+1
  let D := S-R
  have zz : 0 < z := Nat.mul_pos (by positivity) hn
  have hs : 1 < S := by omega
  have ds : 0 < D := by dsimp [D]; omega
  have qt : q = 2^(k+1)*(h*S*n)+1 := by dsimp [q,z]; ring
  have aux {a : ℕ} (ha : 0<a) : 2 ≤ h*a*z := by
    have hz : 2 ≤ z := by
      have hpow := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤k+1 by omega)
      have := Nat.mul_le_mul_left (2^(k+1)) hn
      dsimp [z]; nlinarith
    exact hz.trans (by simpa using Nat.mul_le_mul_right z (Nat.mul_pos hh ha))
  have ptrue : p.Prime := hp
  have qtrue : q.Prime := hq
  have pgt : 2 < p := by dsimp [p]; have := aux hR; omega
  have qgt : 2 < q := by dsimp [q]; have := aux (by omega : 0<S); omega
  have fp : f p = 1+f h*f R*f z := by
    rw [f_prime p ptrue,if_neg (by omega),show p-1=h*R*z by dsimp [p],
      f_mul (Nat.mul_pos hh hR) zz,f_mul hh hR]
  have fq : f q = 1+f h*f S*f z := by
    rw [f_prime q qtrue,if_neg (by omega),show q-1=h*S*z by dsimp [q],
      f_mul (Nat.mul_pos hh (by omega)) zz,f_mul hh (by omega)]
  have sum : D+R*q = S*p := by
    have e : D+R=S := Nat.sub_add_cancel hrs.le
    dsimp [p,q]
    calc
      D+R*(h*S*z+1) = D+R+S*(h*R*z) := by ring
      _ = S*(h*R*z+1) := by rw [e]; ring
  have sq : S < q := by
    have rr : 1 ≤ h*z := Nat.mul_pos hh zz
    have := Nat.mul_le_mul_left S rr
    dsimp [q]; nlinarith
  have nz : n < q := by
    have ez : n ≤ z := by simpa [z] using Nat.mul_le_mul_right n (pow_pos (by decide : 0<2) (k+1))
    have mult : z ≤ h*S*z := by simpa using Nat.mul_le_mul_right z (Nat.mul_pos hh (by omega : 0<S))
    dsimp [q]; omega
  have qb : q ≤ R*q := by simpa using Nat.mul_le_mul_right q hR
  refine ⟨D,R*q,lt_of_lt_of_le nz qb,ds,by positivity,?_,?_,?_,?_⟩
  · rw [sum]
    exact Nat.not_prime_mul (by omega) ptrue.ne_one
  · exact (Nat.coprime_sub_self_left hrs.le |>.mpr cop.symm).mul_right
      (qtrue.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ds (by dsimp [D];omega))).symm
  · exact (wronskian_negative D R q k (h*S*n) ds hR
      (Nat.mul_pos (Nat.mul_pos hh (by omega)) hn) qtrue qt hk).ne
  · rw [sum,f_mul hR qtrue.pos,f_mul (by omega) ptrue.pos,fp,fq,compat]
    dsimp [D]
    ring

/-- The five previously known geometric Mersenne slopes are maximal within
that construction. A multiple of six in the exponent introduces the factor
9 in the integer and the repeated factor (X+1)^2 in its polynomial. -/
lemma mersenne_bad {k : ℕ} (hk : 0 < k) (hd : 6 ∣ k) :
    (X-1)*f (2^k-1) ≠ (X:ℤ[X])^k-1 := by
  intro eq
  have pm : 1 < 2^k := Nat.one_lt_pow hk.ne' (by decide)
  have dv : 9 ∣ 2^k-1 := by
    obtain ⟨l,hl⟩ := hd
    have e : 2^k ≡ 1 [MOD 9] := by
      rw [hl,pow_mul]
      simpa only [one_pow] using (show 2^6 ≡ 1 [MOD 9] by decide).pow l
    change 2^k%9=1 at e
    omega
  obtain ⟨m,hm⟩ := dv
  have mp : 0 < m := by omega
  have f3 : f 3 = 1+X := by rw [f_prime 3 (by decide)]; norm_num [f_two]
  have f9 : f 9 = (1+X)^2 := by rw [show 9=3^2 by decide,f_pow (by decide),f3]
  rw [hm,f_mul (by decide) mp,f9] at eq
  have eq' : (X:ℤ[X])^k-1 = (1+X)^2*((X-1)*f m) := by rw [← eq]; ring
  have deriv := congrArg (fun P : ℤ[X] => P.derivative.eval (-1)) eq'
  simp [derivative_mul,derivative_pow] at deriv
  exact hk.ne' deriv

lemma mersenne_diff {i j : ℕ} (ij : i < j)
    (hi : (X-1)*f (2^i-1)=(X:ℤ[X])^i-1)
    (hj : (X-1)*f (2^j-1)=(X:ℤ[X])^j-1)
    (hc : f (2^j-1)=f (2^i-1)+f ((2^j-1)-(2^i-1))) :
    ¬ 6 ∣ j-i := by
  have pp : 0 < 2^i := by positivity
  have qq : 0 < 2^j := by positivity
  have rr : 1 < 2^(j-i) := Nat.one_lt_pow (by omega) (by decide)
  have add : 2^j = 2^i*2^(j-i) := by rw [← pow_add]; congr 1; omega
  have ds : (2^j-1)-(2^i-1) = 2^i*(2^(j-i)-1) := by rw [Nat.mul_sub,←add]; omega
  rw [ds,f_mul pp (by omega),f_pow (by decide : 0 < 2),f_two] at hc
  rw [hc,mul_add,hi] at hj
  have xj : (X:ℤ[X])^j = X^i*X^(j-i) := by rw [←pow_add]; congr 1; omega
  rw [xj] at hj
  intro bad
  apply mersenne_bad (by omega) bad
  apply mul_left_cancel₀ (pow_ne_zero i (X_ne_zero (R:=ℤ)))
  linear_combination hj

theorem geometric_mersenne_bound (s : Finset ℕ) (pos : ∀ i ∈ s, 0 < i)
    (geom : ∀ i ∈ s, (X-1)*f (2^i-1)=(X:ℤ[X])^i-1)
    (compat : ∀ i ∈ s, ∀ j ∈ s, i < j → f (2^j-1)=f (2^i-1)+f ((2^j-1)-(2^i-1))) :
    s.card ≤ 5 := by
  let code (i : s) : Fin 5 := ⟨(i:ℕ)%6-1, by have := Nat.mod_lt (i:ℕ) (by decide : 0 < 6); omega⟩
  have nonzero (i : s) : (i:ℕ)%6 ≠ 0 := by
    intro hz
    exact mersenne_bad (pos i i.2) (Nat.dvd_of_mod_eq_zero hz) (geom i i.2)
  have not_lt (i j : s) (ij : (i:ℕ) < j) (h : code i=code j) : False := by
    have e := congrArg Fin.val h
    change (i:ℕ)%6-1=(j:ℕ)%6-1 at e
    have ni := nonzero i
    have nj := nonzero j
    apply mersenne_diff ij (geom i i.2) (geom j j.2) (compat i i.2 j j.2 ij)
    omega
  have inj : Function.Injective code := by
    intro i j h
    apply Subtype.ext
    rcases lt_trichotomy (i:ℕ) j with hlt|heq|hlt
    · exact (not_lt i j hlt h).elim
    · exact heq
    · exact (not_lt j i hlt h.symm).elim
  simpa using Fintype.card_le_of_injective code inj

/-- If all Ts+1 are prime, a single scaling and shift adjoins the slope 1
and increases the size of a compatible positive family by one. -/
theorem lift_compatible (A : Finset ℕ) (T : ℕ) (hT : 2 ≤ T) (pos : ∀ a ∈ A, 0<a)
    (compatible : ∀ a ∈ A, ∀ b ∈ A, a<b → f b=f a+f (b-a))
    (pr : ∀ a ∈ A, (T*a+1).Prime) :
    let B := insert 1 (A.image (fun a => T*a+1))
    B.card=A.card+1 ∧ ∀ x ∈ B, ∀ y ∈ B, x<y → f y=f x+f (y-x) := by
  let L (a : ℕ) := T*a+1
  have gt (a : ℕ) (ha : a ∈ A) : 2 < L a := by
    have := Nat.mul_le_mul_left T (pos a ha)
    dsimp [L]; omega
  have split (a : ℕ) (ha : a ∈ A) : f (L a)=1+f T*f a := by
    rw [f_prime (L a) (pr a ha),if_neg (by have := gt a ha;omega),
      show L a-1=T*a by rfl,f_mul (by omega) (pos a ha)]
  have inj : Function.Injective L := by
    intro a b e
    have : T*a=T*b := by simpa [L] using e
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<T) this
  have miss : 1 ∉ A.image L := by
    rintro h
    obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp h
    have := gt a ha
    omega
  change (insert 1 (A.image L)).card=_ ∧ _
  constructor
  · rw [card_insert_of_notMem miss,card_image_of_injective _ inj]
  · intro x hx y hy xy
    change x ∈ insert 1 (A.image L) at hx
    change y ∈ insert 1 (A.image L) at hy
    rcases mem_insert.mp hy with rfl|hy
    · rcases mem_insert.mp hx with rfl|hx
      · omega
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
        have := gt a ha
        omega
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rcases mem_insert.mp hx with rfl|hx
    · rw [split b hb,show L b-1=T*b by rfl,f_one,f_mul (by omega) (pos b hb)]
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      have ab : a<b := Nat.lt_of_mul_lt_mul_left (by simpa [L] using xy : T*a<T*b)
      have dif : L b-L a=T*(b-a) := by dsimp [L];rw [Nat.mul_sub];omega
      rw [split b hb,split a ha,dif,f_mul (by omega) (by omega),compatible a ha b hb ab]
      ring

/-- Evaluate modular powers along binary digits using kernel arithmetic. -/
private lemma binary_power (p a e : ℕ) :
    (a:ZMod p)^e = (((Nat.digits 2 e).foldr (fun b t : ℕ => (a^b*t*t)%p) 1 : ℕ):ZMod p) := by
  have step (l : List ℕ) :
      (a:ZMod p)^(Nat.ofDigits 2 l) =
        ((l.foldr (fun b t : ℕ => (a^b*t*t)%p) 1 : ℕ):ZMod p) := by
    induction l with
    | nil => simp
    | cons b l ih =>
      simp only [Nat.ofDigits_cons,List.foldr_cons,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,
        pow_add,two_mul,ih]
      ring
  simpa only [Nat.ofDigits_digits] using step (Nat.digits 2 e)

set_option maxHeartbeats 2400000 in
private lemma ten_slopes : ∀ a ∈ ({14,15,19,21,93,237,273,777,1641,7833}:Finset ℕ), ∀ b ∈ ({14,15,19,21,93,237,273,777,1641,7833}:Finset ℕ), a<b → f b=f a+f (b-a) := by
  have v3 : f 3 = 1+X := by rw [f_prime 3 (by norm_num),if_neg (by decide),show 3-1=2 by decide,f_two]
  have v6 : f 6 = X*(1+X) := by rw [show 6=2*3 by decide,f_mul (by decide) (by decide),f_two,v3]
  have v7 : f 7 = 1+X*(1+X) := by rw [f_prime 7 (by norm_num),if_neg (by decide),show 7-1=6 by decide,v6]
  have v14 : f 14 = X*(1+X*(1+X)) := by rw [show 14=2*7 by decide,f_mul (by decide) (by decide),f_two,v7]
  have v4 : f 4 = X*(X) := by rw [show 4=2*2 by decide,f_mul (by decide) (by decide),f_two]
  have v5 : f 5 = 1+X*(X) := by rw [f_prime 5 (by norm_num),if_neg (by decide),show 5-1=4 by decide,v4]
  have v12 : f 12 = X*(X*(1+X)) := by rw [show 12=2*6 by decide,f_mul (by decide) (by decide),f_two,v6]
  have v13 : f 13 = 1+X*(X*(1+X)) := by rw [f_prime 13 (by norm_num),if_neg (by decide),show 13-1=12 by decide,v12]
  have v39 : f 39 = 1+X*(1+X*(1+X*(2+X))) := by rw [show 39=3*13 by decide,f_mul (by decide) (by decide),v3,v13]; ring
  have v78 : f 78 = X*(1+X*(1+X*(1+X*(2+X)))) := by rw [show 78=2*39 by decide,f_mul (by decide) (by decide),f_two,v39]
  have v79 : f 79 = 1+X*(1+X*(1+X*(1+X*(2+X)))) := by rw [f_prime 79 (by norm_num),if_neg (by decide),show 79-1=78 by decide,v78]
  have v9 : f 9 = 1+X*(2+X) := by rw [show 9=3*3 by decide,f_mul (by decide) (by decide),v3]; ring
  have v18 : f 18 = X*(1+X*(2+X)) := by rw [show 18=2*9 by decide,f_mul (by decide) (by decide),f_two,v9]
  have v36 : f 36 = X*(X*(1+X*(2+X))) := by rw [show 36=2*18 by decide,f_mul (by decide) (by decide),f_two,v18]
  have v37 : f 37 = 1+X*(X*(1+X*(2+X))) := by rw [f_prime 37 (by norm_num),if_neg (by decide),show 37-1=36 by decide,v36]
  have v111 : f 111 = 1+X*(1+X*(1+X*(3+X*(3+X)))) := by rw [show 111=3*37 by decide,f_mul (by decide) (by decide),v3,v37]; ring
  have v222 : f 222 = X*(1+X*(1+X*(1+X*(3+X*(3+X))))) := by rw [show 222=2*111 by decide,f_mul (by decide) (by decide),f_two,v111]
  have v223 : f 223 = 1+X*(1+X*(1+X*(1+X*(3+X*(3+X))))) := by rw [f_prime 223 (by norm_num),if_neg (by decide),show 223-1=222 by decide,v222]
  have v259 : f 259 = 1+X*(1+X*(2+X*(3+X*(4+X*(3+X))))) := by rw [show 259=7*37 by decide,f_mul (by decide) (by decide),v7,v37]; ring
  have v27 : f 27 = 1+X*(3+X*(3+X)) := by rw [show 27=3*9 by decide,f_mul (by decide) (by decide),v3,v9]; ring
  have v54 : f 54 = X*(1+X*(3+X*(3+X))) := by rw [show 54=2*27 by decide,f_mul (by decide) (by decide),f_two,v27]
  have v108 : f 108 = X*(X*(1+X*(3+X*(3+X)))) := by rw [show 108=2*54 by decide,f_mul (by decide) (by decide),f_two,v54]
  have v109 : f 109 = 1+X*(X*(1+X*(3+X*(3+X)))) := by rw [f_prime 109 (by norm_num),if_neg (by decide),show 109-1=108 by decide,v108]
  have v763 : f 763 = 1+X*(1+X*(2+X*(4+X*(7+X*(7+X*(4+X)))))) := by rw [show 763=7*109 by decide,f_mul (by decide) (by decide),v7,v109]; ring
  have v15 : f 15 = 1+X*(1+X*(1+X)) := by rw [show 15=3*5 by decide,f_mul (by decide) (by decide),v3,v5]; ring
  have v45 : f 45 = 1+X*(2+X*(2+X*(2+X))) := by rw [show 45=3*15 by decide,f_mul (by decide) (by decide),v3,v15]; ring
  have v135 : f 135 = 1+X*(3+X*(4+X*(4+X*(3+X)))) := by rw [show 135=3*45 by decide,f_mul (by decide) (by decide),v3,v45]; ring
  have v270 : f 270 = X*(1+X*(3+X*(4+X*(4+X*(3+X))))) := by rw [show 270=2*135 by decide,f_mul (by decide) (by decide),f_two,v135]
  have v271 : f 271 = 1+X*(1+X*(3+X*(4+X*(4+X*(3+X))))) := by rw [f_prime 271 (by norm_num),if_neg (by decide),show 271-1=270 by decide,v270]
  have v813 : f 813 = 1+X*(2+X*(4+X*(7+X*(8+X*(7+X*(4+X)))))) := by rw [show 813=3*271 by decide,f_mul (by decide) (by decide),v3,v271]; ring
  have v1626 : f 1626 = X*(1+X*(2+X*(4+X*(7+X*(8+X*(7+X*(4+X))))))) := by rw [show 1626=2*813 by decide,f_mul (by decide) (by decide),f_two,v813]
  have v1627 : f 1627 = 1+X*(1+X*(2+X*(4+X*(7+X*(8+X*(7+X*(4+X))))))) := by rw [f_prime 1627 (by norm_num),if_neg (by decide),show 1627-1=1626 by decide,v1626]
  have v30 : f 30 = X*(1+X*(1+X*(1+X))) := by rw [show 30=2*15 by decide,f_mul (by decide) (by decide),f_two,v15]
  have v31 : f 31 = 1+X*(1+X*(1+X*(1+X))) := by rw [f_prime 31 (by norm_num),if_neg (by decide),show 31-1=30 by decide,v30]
  have v93 : f 93 = 1+X*(2+X*(2+X*(2+X*(2+X)))) := by rw [show 93=3*31 by decide,f_mul (by decide) (by decide),v3,v31]; ring
  have v279 : f 279 = 1+X*(3+X*(4+X*(4+X*(4+X*(3+X))))) := by rw [show 279=3*93 by decide,f_mul (by decide) (by decide),v3,v93]; ring
  have v558 : f 558 = X*(1+X*(3+X*(4+X*(4+X*(4+X*(3+X)))))) := by rw [show 558=2*279 by decide,f_mul (by decide) (by decide),f_two,v279]
  have v1116 : f 1116 = X*(X*(1+X*(3+X*(4+X*(4+X*(4+X*(3+X))))))) := by rw [show 1116=2*558 by decide,f_mul (by decide) (by decide),f_two,v558]
  have v1117 : f 1117 = 1+X*(X*(1+X*(3+X*(4+X*(4+X*(4+X*(3+X))))))) := by rw [f_prime 1117 (by norm_num),if_neg (by decide),show 1117-1=1116 by decide,v1116]
  have v7819 : f 7819 = 1+X*(1+X*(2+X*(4+X*(8+X*(11+X*(12+X*(11+X*(8+X*(4+X))))))))) := by rw [show 7819=7*1117 by decide,f_mul (by decide) (by decide),v7,v1117]; ring
  have v21 : f 21 = 1+X*(2+X*(2+X)) := by rw [show 21=3*7 by decide,f_mul (by decide) (by decide),v3,v7]; ring
  have v42 : f 42 = X*(1+X*(2+X*(2+X))) := by rw [show 42=2*21 by decide,f_mul (by decide) (by decide),f_two,v21]
  have v43 : f 43 = 1+X*(1+X*(2+X*(2+X))) := by rw [f_prime 43 (by norm_num),if_neg (by decide),show 43-1=42 by decide,v42]
  have v129 : f 129 = 1+X*(2+X*(3+X*(4+X*(3+X)))) := by rw [show 129=3*43 by decide,f_mul (by decide) (by decide),v3,v43]; ring
  have v258 : f 258 = X*(1+X*(2+X*(3+X*(4+X*(3+X))))) := by rw [show 258=2*129 by decide,f_mul (by decide) (by decide),f_two,v129]
  have v63 : f 63 = 1+X*(3+X*(4+X*(3+X))) := by rw [show 63=3*21 by decide,f_mul (by decide) (by decide),v3,v21]; ring
  have v126 : f 126 = X*(1+X*(3+X*(4+X*(3+X)))) := by rw [show 126=2*63 by decide,f_mul (by decide) (by decide),f_two,v63]
  have v127 : f 127 = 1+X*(1+X*(3+X*(4+X*(3+X)))) := by rw [f_prime 127 (by norm_num),if_neg (by decide),show 127-1=126 by decide,v126]
  have v381 : f 381 = 1+X*(2+X*(4+X*(7+X*(7+X*(4+X))))) := by rw [show 381=3*127 by decide,f_mul (by decide) (by decide),v3,v127]; ring
  have v762 : f 762 = X*(1+X*(2+X*(4+X*(7+X*(7+X*(4+X)))))) := by rw [show 762=2*381 by decide,f_mul (by decide) (by decide),f_two,v381]
  have v217 : f 217 = 1+X*(2+X*(3+X*(3+X*(3+X*(2+X))))) := by rw [show 217=7*31 by decide,f_mul (by decide) (by decide),v7,v31]; ring
  have v651 : f 651 = 1+X*(3+X*(5+X*(6+X*(6+X*(5+X*(3+X)))))) := by rw [show 651=3*217 by decide,f_mul (by decide) (by decide),v3,v217]; ring
  have v1302 : f 1302 = X*(1+X*(3+X*(5+X*(6+X*(6+X*(5+X*(3+X))))))) := by rw [show 1302=2*651 by decide,f_mul (by decide) (by decide),f_two,v651]
  have v1303 : f 1303 = 1+X*(1+X*(3+X*(5+X*(6+X*(6+X*(5+X*(3+X))))))) := by rw [f_prime 1303 (by norm_num),if_neg (by decide),show 1303-1=1302 by decide,v1302]
  have v3909 : f 3909 = 1+X*(2+X*(4+X*(8+X*(11+X*(12+X*(11+X*(8+X*(4+X)))))))) := by rw [show 3909=3*1303 by decide,f_mul (by decide) (by decide),v3,v1303]; ring
  have v7818 : f 7818 = X*(1+X*(2+X*(4+X*(8+X*(11+X*(12+X*(11+X*(8+X*(4+X))))))))) := by rw [show 7818=2*3909 by decide,f_mul (by decide) (by decide),f_two,v3909]
  have v19 : f 19 = 1+X*(1+X*(2+X)) := by rw [f_prime 19 (by norm_num),if_neg (by decide),show 19-1=18 by decide,v18]
  have v74 : f 74 = X*(1+X*(X*(1+X*(2+X)))) := by rw [show 74=2*37 by decide,f_mul (by decide) (by decide),f_two,v37]
  have v218 : f 218 = X*(1+X*(X*(1+X*(3+X*(3+X))))) := by rw [show 218=2*109 by decide,f_mul (by decide) (by decide),f_two,v109]
  have v254 : f 254 = X*(1+X*(1+X*(3+X*(4+X*(3+X))))) := by rw [show 254=2*127 by decide,f_mul (by decide) (by decide),f_two,v127]
  have v189 : f 189 = 1+X*(4+X*(7+X*(7+X*(4+X)))) := by rw [show 189=3*63 by decide,f_mul (by decide) (by decide),v3,v63]; ring
  have v378 : f 378 = X*(1+X*(4+X*(7+X*(7+X*(4+X))))) := by rw [show 378=2*189 by decide,f_mul (by decide) (by decide),f_two,v189]
  have v379 : f 379 = 1+X*(1+X*(4+X*(7+X*(7+X*(4+X))))) := by rw [f_prime 379 (by norm_num),if_neg (by decide),show 379-1=378 by decide,v378]
  have v758 : f 758 = X*(1+X*(1+X*(4+X*(7+X*(7+X*(4+X)))))) := by rw [show 758=2*379 by decide,f_mul (by decide) (by decide),f_two,v379]
  have v405 : f 405 = 1+X*(4+X*(7+X*(8+X*(7+X*(4+X))))) := by rw [show 405=3*135 by decide,f_mul (by decide) (by decide),v3,v135]; ring
  have v810 : f 810 = X*(1+X*(4+X*(7+X*(8+X*(7+X*(4+X)))))) := by rw [show 810=2*405 by decide,f_mul (by decide) (by decide),f_two,v405]
  have v811 : f 811 = 1+X*(1+X*(4+X*(7+X*(8+X*(7+X*(4+X)))))) := by rw [f_prime 811 (by norm_num),if_neg (by decide),show 811-1=810 by decide,v810]
  have v1622 : f 1622 = X*(1+X*(1+X*(4+X*(7+X*(8+X*(7+X*(4+X))))))) := by rw [show 1622=2*811 by decide,f_mul (by decide) (by decide),f_two,v811]
  have v1953 : f 1953 = 1+X*(4+X*(8+X*(11+X*(12+X*(11+X*(8+X*(4+X))))))) := by rw [show 1953=3*651 by decide,f_mul (by decide) (by decide),v3,v651]; ring
  have v3906 : f 3906 = X*(1+X*(4+X*(8+X*(11+X*(12+X*(11+X*(8+X*(4+X)))))))) := by rw [show 3906=2*1953 by decide,f_mul (by decide) (by decide),f_two,v1953]
  have v3907 : f 3907 = 1+X*(1+X*(4+X*(8+X*(11+X*(12+X*(11+X*(8+X*(4+X)))))))) := by rw [f_prime 3907 (by norm_num),if_neg (by decide),show 3907-1=3906 by decide,v3906]
  have v7814 : f 7814 = X*(1+X*(1+X*(4+X*(8+X*(11+X*(12+X*(11+X*(8+X*(4+X))))))))) := by rw [show 7814=2*3907 by decide,f_mul (by decide) (by decide),f_two,v3907]
  have v72 : f 72 = X*(X*(X*(1+X*(2+X)))) := by rw [show 72=2*36 by decide,f_mul (by decide) (by decide),f_two,v36]
  have v216 : f 216 = X*(X*(X*(1+X*(3+X*(3+X))))) := by rw [show 216=2*108 by decide,f_mul (by decide) (by decide),f_two,v108]
  have v252 : f 252 = X*(X*(1+X*(3+X*(4+X*(3+X))))) := by rw [show 252=2*126 by decide,f_mul (by decide) (by decide),f_two,v126]
  have v756 : f 756 = X*(X*(1+X*(4+X*(7+X*(7+X*(4+X)))))) := by rw [show 756=2*378 by decide,f_mul (by decide) (by decide),f_two,v378]
  have v1620 : f 1620 = X*(X*(1+X*(4+X*(7+X*(8+X*(7+X*(4+X))))))) := by rw [show 1620=2*810 by decide,f_mul (by decide) (by decide),f_two,v810]
  have v7812 : f 7812 = X*(X*(1+X*(4+X*(8+X*(11+X*(12+X*(11+X*(8+X*(4+X))))))))) := by rw [show 7812=2*3906 by decide,f_mul (by decide) (by decide),f_two,v3906]
  have v144 : f 144 = X*(X*(X*(X*(1+X*(2+X))))) := by rw [show 144=2*72 by decide,f_mul (by decide) (by decide),f_two,v72]
  have v90 : f 90 = X*(1+X*(2+X*(2+X*(2+X)))) := by rw [show 90=2*45 by decide,f_mul (by decide) (by decide),f_two,v45]
  have v180 : f 180 = X*(X*(1+X*(2+X*(2+X*(2+X))))) := by rw [show 180=2*90 by decide,f_mul (by decide) (by decide),f_two,v90]
  have v57 : f 57 = 1+X*(2+X*(3+X*(3+X))) := by rw [show 57=3*19 by decide,f_mul (by decide) (by decide),v3,v19]; ring
  have v171 : f 171 = 1+X*(3+X*(5+X*(6+X*(4+X)))) := by rw [show 171=3*57 by decide,f_mul (by decide) (by decide),v3,v57]; ring
  have v342 : f 342 = X*(1+X*(3+X*(5+X*(6+X*(4+X))))) := by rw [show 342=2*171 by decide,f_mul (by decide) (by decide),f_two,v171]
  have v684 : f 684 = X*(X*(1+X*(3+X*(5+X*(6+X*(4+X)))))) := by rw [show 684=2*342 by decide,f_mul (by decide) (by decide),f_two,v342]
  have v387 : f 387 = 1+X*(3+X*(5+X*(7+X*(7+X*(4+X))))) := by rw [show 387=3*129 by decide,f_mul (by decide) (by decide),v3,v129]; ring
  have v774 : f 774 = X*(1+X*(3+X*(5+X*(7+X*(7+X*(4+X)))))) := by rw [show 774=2*387 by decide,f_mul (by decide) (by decide),f_two,v387]
  have v1548 : f 1548 = X*(X*(1+X*(3+X*(5+X*(7+X*(7+X*(4+X))))))) := by rw [show 1548=2*774 by decide,f_mul (by decide) (by decide),f_two,v774]
  have v215 : f 215 = 1+X*(1+X*(3+X*(3+X*(3+X*(2+X))))) := by rw [show 215=5*43 by decide,f_mul (by decide) (by decide),v5,v43]; ring
  have v645 : f 645 = 1+X*(2+X*(4+X*(6+X*(6+X*(5+X*(3+X)))))) := by rw [show 645=3*215 by decide,f_mul (by decide) (by decide),v3,v215]; ring
  have v1935 : f 1935 = 1+X*(3+X*(6+X*(10+X*(12+X*(11+X*(8+X*(4+X))))))) := by rw [show 1935=3*645 by decide,f_mul (by decide) (by decide),v3,v645]; ring
  have v3870 : f 3870 = X*(1+X*(3+X*(6+X*(10+X*(12+X*(11+X*(8+X*(4+X)))))))) := by rw [show 3870=2*1935 by decide,f_mul (by decide) (by decide),f_two,v1935]
  have v7740 : f 7740 = X*(X*(1+X*(3+X*(6+X*(10+X*(12+X*(11+X*(8+X*(4+X))))))))) := by rw [show 7740=2*3870 by decide,f_mul (by decide) (by decide),f_two,v3870]
  have v237 : f 237 = 1+X*(2+X*(2+X*(2+X*(3+X*(3+X))))) := by rw [show 237=3*79 by decide,f_mul (by decide) (by decide),v3,v79]; ring
  have v540 : f 540 = X*(X*(1+X*(3+X*(4+X*(4+X*(3+X)))))) := by rw [show 540=2*270 by decide,f_mul (by decide) (by decide),f_two,v270]
  have v117 : f 117 = 1+X*(2+X*(2+X*(3+X*(3+X)))) := by rw [show 117=3*39 by decide,f_mul (by decide) (by decide),v3,v39]; ring
  have v351 : f 351 = 1+X*(3+X*(4+X*(5+X*(6+X*(4+X))))) := by rw [show 351=3*117 by decide,f_mul (by decide) (by decide),v3,v117]; ring
  have v702 : f 702 = X*(1+X*(3+X*(4+X*(5+X*(6+X*(4+X)))))) := by rw [show 702=2*351 by decide,f_mul (by decide) (by decide),f_two,v351]
  have v1404 : f 1404 = X*(X*(1+X*(3+X*(4+X*(5+X*(6+X*(4+X))))))) := by rw [show 1404=2*702 by decide,f_mul (by decide) (by decide),f_two,v702]
  have v35 : f 35 = 1+X*(1+X*(2+X*(1+X))) := by rw [show 35=5*7 by decide,f_mul (by decide) (by decide),v5,v7]; ring
  have v105 : f 105 = 1+X*(2+X*(3+X*(3+X*(2+X)))) := by rw [show 105=3*35 by decide,f_mul (by decide) (by decide),v3,v35]; ring
  have v210 : f 210 = X*(1+X*(2+X*(3+X*(3+X*(2+X))))) := by rw [show 210=2*105 by decide,f_mul (by decide) (by decide),f_two,v105]
  have v211 : f 211 = 1+X*(1+X*(2+X*(3+X*(3+X*(2+X))))) := by rw [f_prime 211 (by norm_num),if_neg (by decide),show 211-1=210 by decide,v210]
  have v633 : f 633 = 1+X*(2+X*(3+X*(5+X*(6+X*(5+X*(3+X)))))) := by rw [show 633=3*211 by decide,f_mul (by decide) (by decide),v3,v211]; ring
  have v1899 : f 1899 = 1+X*(3+X*(5+X*(8+X*(11+X*(11+X*(8+X*(4+X))))))) := by rw [show 1899=3*633 by decide,f_mul (by decide) (by decide),v3,v633]; ring
  have v3798 : f 3798 = X*(1+X*(3+X*(5+X*(8+X*(11+X*(11+X*(8+X*(4+X)))))))) := by rw [show 3798=2*1899 by decide,f_mul (by decide) (by decide),f_two,v1899]
  have v7596 : f 7596 = X*(X*(1+X*(3+X*(5+X*(8+X*(11+X*(11+X*(8+X*(4+X))))))))) := by rw [show 7596=2*3798 by decide,f_mul (by decide) (by decide),f_two,v3798]
  have v91 : f 91 = 1+X*(1+X*(2+X*(2+X*(2+X)))) := by rw [show 91=7*13 by decide,f_mul (by decide) (by decide),v7,v13]; ring
  have v273 : f 273 = 1+X*(2+X*(3+X*(4+X*(4+X*(3+X))))) := by rw [show 273=3*91 by decide,f_mul (by decide) (by decide),v3,v91]; ring
  have v504 : f 504 = X*(X*(X*(1+X*(3+X*(4+X*(3+X)))))) := by rw [show 504=2*252 by decide,f_mul (by decide) (by decide),f_two,v252]
  have v1368 : f 1368 = X*(X*(X*(1+X*(3+X*(5+X*(6+X*(4+X))))))) := by rw [show 1368=2*684 by decide,f_mul (by decide) (by decide),f_two,v684]
  have v315 : f 315 = 1+X*(3+X*(5+X*(6+X*(5+X*(3+X))))) := by rw [show 315=3*105 by decide,f_mul (by decide) (by decide),v3,v105]; ring
  have v945 : f 945 = 1+X*(4+X*(8+X*(11+X*(11+X*(8+X*(4+X)))))) := by rw [show 945=3*315 by decide,f_mul (by decide) (by decide),v3,v315]; ring
  have v1890 : f 1890 = X*(1+X*(4+X*(8+X*(11+X*(11+X*(8+X*(4+X))))))) := by rw [show 1890=2*945 by decide,f_mul (by decide) (by decide),f_two,v945]
  have v3780 : f 3780 = X*(X*(1+X*(4+X*(8+X*(11+X*(11+X*(8+X*(4+X)))))))) := by rw [show 3780=2*1890 by decide,f_mul (by decide) (by decide),f_two,v1890]
  have v7560 : f 7560 = X*(X*(X*(1+X*(4+X*(8+X*(11+X*(11+X*(8+X*(4+X))))))))) := by rw [show 7560=2*3780 by decide,f_mul (by decide) (by decide),f_two,v3780]
  have v777 : f 777 = 1+X*(2+X*(3+X*(5+X*(7+X*(7+X*(4+X)))))) := by rw [show 777=3*259 by decide,f_mul (by decide) (by decide),v3,v259]; ring
  have v432 : f 432 = X*(X*(X*(X*(1+X*(3+X*(3+X)))))) := by rw [show 432=2*216 by decide,f_mul (by decide) (by decide),f_two,v216]
  have v864 : f 864 = X*(X*(X*(X*(X*(1+X*(3+X*(3+X))))))) := by rw [show 864=2*432 by decide,f_mul (by decide) (by decide),f_two,v432]
  have v49 : f 49 = 1+X*(2+X*(3+X*(2+X))) := by rw [show 49=7*7 by decide,f_mul (by decide) (by decide),v7]; ring
  have v147 : f 147 = 1+X*(3+X*(5+X*(5+X*(3+X)))) := by rw [show 147=3*49 by decide,f_mul (by decide) (by decide),v3,v49]; ring
  have v441 : f 441 = 1+X*(4+X*(8+X*(10+X*(8+X*(4+X))))) := by rw [show 441=3*147 by decide,f_mul (by decide) (by decide),v3,v147]; ring
  have v882 : f 882 = X*(1+X*(4+X*(8+X*(10+X*(8+X*(4+X)))))) := by rw [show 882=2*441 by decide,f_mul (by decide) (by decide),f_two,v441]
  have v1764 : f 1764 = X*(X*(1+X*(4+X*(8+X*(10+X*(8+X*(4+X))))))) := by rw [show 1764=2*882 by decide,f_mul (by decide) (by decide),f_two,v882]
  have v3528 : f 3528 = X*(X*(X*(1+X*(4+X*(8+X*(10+X*(8+X*(4+X)))))))) := by rw [show 3528=2*1764 by decide,f_mul (by decide) (by decide),f_two,v1764]
  have v7056 : f 7056 = X*(X*(X*(X*(1+X*(4+X*(8+X*(10+X*(8+X*(4+X))))))))) := by rw [show 7056=2*3528 by decide,f_mul (by decide) (by decide),f_two,v3528]
  have v546 : f 546 = X*(1+X*(2+X*(3+X*(4+X*(4+X*(3+X)))))) := by rw [show 546=2*273 by decide,f_mul (by decide) (by decide),f_two,v273]
  have v547 : f 547 = 1+X*(1+X*(2+X*(3+X*(4+X*(4+X*(3+X)))))) := by rw [f_prime 547 (by norm_num),if_neg (by decide),show 547-1=546 by decide,v546]
  have v1641 : f 1641 = 1+X*(2+X*(3+X*(5+X*(7+X*(8+X*(7+X*(4+X))))))) := by rw [show 1641=3*547 by decide,f_mul (by decide) (by decide),v3,v547]; ring
  have v3096 : f 3096 = X*(X*(X*(1+X*(3+X*(5+X*(7+X*(7+X*(4+X)))))))) := by rw [show 3096=2*1548 by decide,f_mul (by decide) (by decide),f_two,v1548]
  have v6192 : f 6192 = X*(X*(X*(X*(1+X*(3+X*(5+X*(7+X*(7+X*(4+X))))))))) := by rw [show 6192=2*3096 by decide,f_mul (by decide) (by decide),f_two,v3096]
  have v186 : f 186 = X*(1+X*(2+X*(2+X*(2+X*(2+X))))) := by rw [show 186=2*93 by decide,f_mul (by decide) (by decide),f_two,v93]
  have v372 : f 372 = X*(X*(1+X*(2+X*(2+X*(2+X*(2+X)))))) := by rw [show 372=2*186 by decide,f_mul (by decide) (by decide),f_two,v186]
  have v373 : f 373 = 1+X*(X*(1+X*(2+X*(2+X*(2+X*(2+X)))))) := by rw [f_prime 373 (by norm_num),if_neg (by decide),show 373-1=372 by decide,v372]
  have v2611 : f 2611 = 1+X*(1+X*(2+X*(3+X*(5+X*(6+X*(6+X*(5+X*(3+X)))))))) := by rw [show 2611=7*373 by decide,f_mul (by decide) (by decide),v7,v373]; ring
  have v7833 : f 7833 = 1+X*(2+X*(3+X*(5+X*(8+X*(11+X*(12+X*(11+X*(8+X*(4+X))))))))) := by rw [show 7833=3*2611 by decide,f_mul (by decide) (by decide),v3,v2611]; ring
  intro a ha b hb ab
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try omega
  all_goals simp only [Nat.reduceSub,f_one,f_two,v4,v5,v6,v7,v14,v15,v19,v21,v36,v72,v74,v78,v79,v93,v144,v180,v216,v218,v222,v223,v237,v252,v254,v258,v259,v273,v504,v540,v684,v756,v758,v762,v763,v777,v864,v1368,v1404,v1548,v1620,v1622,v1626,v1627,v1641,v6192,v7056,v7560,v7596,v7740,v7812,v7814,v7818,v7819,v7833]; ring

set_option maxRecDepth 12000 in
private lemma lift_prime_0 : Nat.Prime 549178928761 := by
  apply lucas_primality 549178928761 ((13:ℕ):ZMod 549178928761)
  · rw [binary_power]; decide +kernel
  · intro l hl hd
    have mem := Nat.mem_primeFactors.mpr ⟨hl,hd,(by decide : 549178928761-1 ≠ 0)⟩
    have factors : (549178928761-1 : ℕ).primeFactors = {2,3,5,7,11,29,113,2591} := by decide +kernel
    rw [factors] at mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [binary_power] <;> decide +kernel

set_option maxRecDepth 12000 in
private lemma lift_prime_1 : Nat.Prime 588405995101 := by
  apply lucas_primality 588405995101 ((6:ℕ):ZMod 588405995101)
  · rw [binary_power]; decide +kernel
  · intro l hl hd
    have mem := Nat.mem_primeFactors.mpr ⟨hl,hd,(by decide : 588405995101-1 ≠ 0)⟩
    have factors : (588405995101-1 : ℕ).primeFactors = {2,3,5,7,11,29,113,2591} := by decide +kernel
    rw [factors] at mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [binary_power] <;> decide +kernel

set_option maxRecDepth 12000 in
private lemma lift_prime_2 : Nat.Prime 745314260461 := by
  apply lucas_primality 745314260461 ((14:ℕ):ZMod 745314260461)
  · rw [binary_power]; decide +kernel
  · intro l hl hd
    have mem := Nat.mem_primeFactors.mpr ⟨hl,hd,(by decide : 745314260461-1 ≠ 0)⟩
    have factors : (745314260461-1 : ℕ).primeFactors = {2,3,5,7,11,19,29,113,2591} := by decide +kernel
    rw [factors] at mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [binary_power] <;> decide +kernel

set_option maxRecDepth 12000 in
private lemma lift_prime_3 : Nat.Prime 823768393141 := by
  apply lucas_primality 823768393141 ((6:ℕ):ZMod 823768393141)
  · rw [binary_power]; decide +kernel
  · intro l hl hd
    have mem := Nat.mem_primeFactors.mpr ⟨hl,hd,(by decide : 823768393141-1 ≠ 0)⟩
    have factors : (823768393141-1 : ℕ).primeFactors = {2,3,5,7,11,29,113,2591} := by decide +kernel
    rw [factors] at mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [binary_power] <;> decide +kernel

set_option maxRecDepth 12000 in
private lemma lift_prime_4 : Nat.Prime 3648117169621 := by
  apply lucas_primality 3648117169621 ((10:ℕ):ZMod 3648117169621)
  · rw [binary_power]; decide +kernel
  · intro l hl hd
    have mem := Nat.mem_primeFactors.mpr ⟨hl,hd,(by decide : 3648117169621-1 ≠ 0)⟩
    have factors : (3648117169621-1 : ℕ).primeFactors = {2,3,5,7,11,29,31,113,2591} := by decide +kernel
    rw [factors] at mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [binary_power] <;> decide +kernel

set_option maxRecDepth 12000 in
private lemma lift_prime_5 : Nat.Prime 9296814722581 := by
  apply lucas_primality 9296814722581 ((6:ℕ):ZMod 9296814722581)
  · rw [binary_power]; decide +kernel
  · intro l hl hd
    have mem := Nat.mem_primeFactors.mpr ⟨hl,hd,(by decide : 9296814722581-1 ≠ 0)⟩
    have factors : (9296814722581-1 : ℕ).primeFactors = {2,3,5,7,11,29,79,113,2591} := by decide +kernel
    rw [factors] at mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [binary_power] <;> decide +kernel

set_option maxRecDepth 12000 in
private lemma lift_prime_6 : Nat.Prime 10708989110821 := by
  apply lucas_primality 10708989110821 ((19:ℕ):ZMod 10708989110821)
  · rw [binary_power]; decide +kernel
  · intro l hl hd
    have mem := Nat.mem_primeFactors.mpr ⟨hl,hd,(by decide : 10708989110821-1 ≠ 0)⟩
    have factors : (10708989110821-1 : ℕ).primeFactors = {2,3,5,7,11,13,29,113,2591} := by decide +kernel
    rw [factors] at mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [binary_power] <;> decide +kernel

set_option maxRecDepth 12000 in
private lemma lift_prime_7 : Nat.Prime 30479430546181 := by
  apply lucas_primality 30479430546181 ((2:ℕ):ZMod 30479430546181)
  · rw [binary_power]; decide +kernel
  · intro l hl hd
    have mem := Nat.mem_primeFactors.mpr ⟨hl,hd,(by decide : 30479430546181-1 ≠ 0)⟩
    have factors : (30479430546181-1 : ℕ).primeFactors = {2,3,5,7,11,29,37,113,2591} := by decide +kernel
    rw [factors] at mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [binary_power] <;> decide +kernel

set_option maxRecDepth 12000 in
private lemma lift_prime_8 : Nat.Prime 64371615863941 := by
  apply lucas_primality 64371615863941 ((2:ℕ):ZMod 64371615863941)
  · rw [binary_power]; decide +kernel
  · intro l hl hd
    have mem := Nat.mem_primeFactors.mpr ⟨hl,hd,(by decide : 64371615863941-1 ≠ 0)⟩
    have factors : (64371615863941-1 : ℕ).primeFactors = {2,3,5,7,11,29,113,547,2591} := by decide +kernel
    rw [factors] at mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [binary_power] <;> decide +kernel

set_option maxRecDepth 12000 in
private lemma lift_prime_9 : Nat.Prime 307265610641221 := by
  apply lucas_primality 307265610641221 ((2:ℕ):ZMod 307265610641221)
  · rw [binary_power]; decide +kernel
  · intro l hl hd
    have mem := Nat.mem_primeFactors.mpr ⟨hl,hd,(by decide : 307265610641221-1 ≠ 0)⟩
    have factors : (307265610641221-1 : ℕ).primeFactors = {2,3,5,7,11,29,113,373,2591} := by decide +kernel
    rw [factors] at mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [binary_power] <;> decide +kernel

/-- An explicit eleven-member family, certified by integer polynomial identities
and primitive-root witnesses for the ten new primes. -/
theorem eleven_slopes : ∃ B : Finset ℕ, B.card=11 ∧ (∀ a ∈ B, 0<a) ∧
    ∀ a ∈ B, ∀ b ∈ B, a<b → f b=f a+f (b-a) := by
  let A : Finset ℕ := {14,15,19,21,93,237,273,777,1641,7833}
  let T : ℕ := 39227066340
  have pos : ∀ a ∈ A, 0<a := by decide
  have primes : ∀ a ∈ A, (T*a+1).Prime := by
    intro a ha
    simp only [A,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change Nat.Prime (39227066340*14+1)
      rw [show 39227066340*14+1=549178928761 by decide]
      exact lift_prime_0
    · change Nat.Prime (39227066340*15+1)
      rw [show 39227066340*15+1=588405995101 by decide]
      exact lift_prime_1
    · change Nat.Prime (39227066340*19+1)
      rw [show 39227066340*19+1=745314260461 by decide]
      exact lift_prime_2
    · change Nat.Prime (39227066340*21+1)
      rw [show 39227066340*21+1=823768393141 by decide]
      exact lift_prime_3
    · change Nat.Prime (39227066340*93+1)
      rw [show 39227066340*93+1=3648117169621 by decide]
      exact lift_prime_4
    · change Nat.Prime (39227066340*237+1)
      rw [show 39227066340*237+1=9296814722581 by decide]
      exact lift_prime_5
    · change Nat.Prime (39227066340*273+1)
      rw [show 39227066340*273+1=10708989110821 by decide]
      exact lift_prime_6
    · change Nat.Prime (39227066340*777+1)
      rw [show 39227066340*777+1=30479430546181 by decide]
      exact lift_prime_7
    · change Nat.Prime (39227066340*1641+1)
      rw [show 39227066340*1641+1=64371615863941 by decide]
      exact lift_prime_8
    · change Nat.Prime (39227066340*7833+1)
      rw [show 39227066340*7833+1=307265610641221 by decide]
      exact lift_prime_9
  obtain ⟨card,compat⟩ := lift_compatible A T (by decide) pos ten_slopes primes
  refine ⟨_,card.trans (by decide),?_,compat⟩
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · decide
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact Nat.succ_pos _


lemma normalize_pair {a b : ℕ} (ha : 0<a) (hab : a<b) (e : f b = f a+f (b-a)) :
    ∃ h R S : ℕ, 0<h ∧ 0<R ∧ R<S ∧ R.Coprime S ∧ a=h*R ∧ b=h*S ∧
      S-R ≤ b ∧ f S=f R+f (S-R) := by
  let h := a.gcd b
  let R := a/h
  let S := b/h
  have hp : 0<h := Nat.gcd_pos_of_pos_left b ha
  have ar : h*R=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have bs : h*S=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have rr : 0<R := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hp
  have rs : R<S := Nat.lt_of_mul_lt_mul_left (by simpa only [ar,bs] using hab : h*R<h*S)
  have dr : 0<S-R := by omega
  have dprod : b-a=h*(S-R) := by rw [← bs,← ar,Nat.mul_sub]
  have dh : f h ≠ 0 := by
    intro hz
    have := (eval_deriv_props h hp).1
    rw [hz,eval_zero] at this
    exact (by exact_mod_cast hp.ne' : (h:ℤ) ≠ 0) this.symm
  refine ⟨h,R,S,hp,rr,rs,Nat.coprime_div_gcd_div_gcd hp,ar.symm,bs.symm,
      (Nat.sub_le S R).trans (Nat.div_le_self b h),?_⟩
  rw [dprod, ← ar, ← bs,f_mul hp rr,f_mul hp (by omega : 0<S),f_mul hp dr,←mul_add] at e
  exact mul_left_cancel₀ dh e

/-- A finite configuration problem. The identity can be checked in integer
polynomial arithmetic for each of the 1225 pairs of proposed slopes. -/
def H1 : Prop := ∃ s : Fin 50 → ℕ, StrictMono s ∧ (∀ i, 0 < s i) ∧
    ∀ i j, i < j → f (s j) = f (s i) + f (s j - s i)

/-- The specialized analytic input is Ford's DHL*(50;2) (Lemma 2 of
"Solutions of φ(n)=φ(n+k) and σ(n)=σ(n+k)"). These distinct positive-slope
forms are admissible, since their common constant term is 1. -/
def H2 : Prop := ∀ s : Fin 50 → ℕ, StrictMono s → (∀ i, 0 < s i) →
    ∀ k B : ℕ, ∃ n : ℕ, B<n ∧ ∃ i j : Fin 50, i<j ∧
      (s i*(2^(k+1)*n)+1).Prime ∧ (s j*(2^(k+1)*n)+1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mo_484769.main := by
  rintro ⟨s,incr,positive,compat⟩ two
  let M := ∑ i, s i
  let k := ∑ d ∈ range (M+1), (4*(f d).derivative.eval 2).natAbs
  by_contra nf
  have fin := Set.not_infinite.mp nf
  obtain ⟨B,hB⟩ := (fin.image Prod.snd).bddAbove
  obtain ⟨n,hn,i,j,ij,pi,pj⟩ := two s incr positive k B
  obtain ⟨h,R,S,hh,rr,rs,cs,eqi,eqj,ds,ok⟩ :=
    normalize_pair (positive i) (incr ij) (compat i j ij)
  have sj : s j ≤ M := Finset.single_le_sum (fun i _ => Nat.zero_le (s i)) (Finset.mem_univ j)
  have dk : (4*(f (S-R)).derivative.eval 2).natAbs ≤ k :=
    Finset.single_le_sum (f:=fun d : ℕ => (4*(f d).derivative.eval 2).natAbs)
      (fun d _ => Nat.zero_le _) (Finset.mem_range.mpr ((ds.trans sj).trans_lt (Nat.lt_succ_self M)))
  have hk : 4*(f (S-R)).derivative.eval 2 < (k:ℤ)+1 := by
    have v := Int.le_natAbs (a:=4*(f (S-R)).derivative.eval 2)
    exact lt_of_le_of_lt (v.trans (Int.ofNat_le.mpr dk)) (by omega)
  rw [eqi] at pi
  rw [eqj] at pj
  obtain ⟨a,b,nb,ha,hb,hc,cop,wr,eqf⟩ := prime_pair h R S k n hh rr rs (by omega) cs ok hk pi pj
  have t := hB (show b ∈ Prod.snd '' {t : ℕ × ℕ | 0 < t.1 ∧ 0 < t.2 ∧ ¬ (t.1+t.2).Prime ∧
      t.1.Coprime t.2 ∧ W t.1 t.2 ≠ 0 ∧ f t.1+f t.2=f (t.1+t.2)} from
    ⟨(a,b),⟨ha,hb,hc,cop,wr,eqf⟩,rfl⟩)
  omega

end OMA.R_mo_484769_R1
